//! `memmove`: copy `n` bytes between possibly overlapping buffers.
//!
//! Payload: `[n][sub][offset][buf: n + |offset| bytes][expected: n + |offset|
//! bytes]` (see [`super::mem`] for `[n][sub]`, `n <= 256`); `offset` is an
//! `i64` slot in `-8..=8`. The move happens inside one buffer: `offset` is
//! `dst - src`, so a negative offset moves towards the start (`dst < src`, a
//! forward copy) and a positive one towards the end (`dst > src`, a backward
//! copy); `|offset| < n` overlaps. `buf` is copied into a guarded stack
//! scratch buffer before the timed window; afterwards the buffer must hold
//! `expected` (the host's `copy_within`), the guards must be intact and the
//! return value must be `dst`.
//!
//! - `fwd_<n>` (offset -1) and `bwd_<n>` (offset +1) (`SUB_DYN`): call the
//!   exported `memmove` symbol through a black-boxed function pointer with a
//!   runtime `n`, so they time our builtin alone (one `callx`).
//! - `fixed_<n>` (`SUB_FIXED`, offset +1): call an `#[inline(never)]` wrapper
//!   around `ptr::copy` with a compile-time `n`, which LLVM expands inline for
//!   small `n` (loading everything before storing, so the direction does not
//!   matter to it). It times what user code gets, wrapper call included; use
//!   it to tune the inline threshold, not to compare with `fwd_*`/`bwd_*`.

#[cfg(target_arch = "bpf")]
use {
    super::{
        measure_with,
        mem::{fixed_case, header, verdict, Scratch, MAX_OFFSET, SUB_DYN},
    },
    crate::wire::Reader,
    core::{ffi::c_void, hint::black_box, ptr},
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn memmove(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
unsafe fn fixed<const N: usize>(dst: *mut u8, src: *const u8) {
    unsafe { ptr::copy(src, dst, N) }
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let Some((n, sub)) = header(r) else {
        return false;
    };
    let Some(offset) = r.u64().map(|o| o as i64) else {
        return false;
    };
    let shift = offset.unsigned_abs() as usize;
    if shift > MAX_OFFSET {
        return false;
    }
    let len = n + shift;
    let (Some(init), Some(expected)) = (r.bytes(len), r.bytes(len)) else {
        return false;
    };
    let Some(mut buf) = Scratch::new(init) else {
        return false;
    };
    // Escapes the buffer, so its initialization is finished before the window.
    let buf = black_box(&raw mut buf);
    let base = Scratch::region(buf);
    let (dst, src) = if offset < 0 {
        (base, unsafe { base.add(shift) })
    } else {
        (unsafe { base.add(shift) }, base)
    };
    let check = |ret_ok: bool| verdict(mode, || ret_ok && unsafe { Scratch::check(buf, expected) });
    if sub == SUB_DYN {
        let f: unsafe extern "C" fn(*mut c_void, *const c_void, usize) -> *mut c_void =
            black_box(memmove);
        measure_with(
            r,
            (f, dst, src, n),
            |(f, d, s, n)| unsafe { f(d.cast(), s.cast_const().cast(), n) },
            |ret| check(ret == dst.cast()),
        )
    } else {
        let Some(f) = fixed_case!(n, fixed, unsafe fn(*mut u8, *const u8)) else {
            return false;
        };
        let f = black_box(f);
        measure_with(
            r,
            (f, dst, src.cast_const()),
            |(f, d, s)| unsafe { f(d, s) },
            |()| check(true),
        )
    }
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::mem::{buf, draw_n, header, name, pattern, random_bytes, slot, FIXED_LENGTHS},
    crate::{
        host::{encode, rng::Rng, Scenario},
        wire::MODE_EXACT,
    },
};

/// Instruction data moving `n` bytes within `init` (`n + |offset|` bytes) by
/// `offset = dst - src`.
#[cfg(not(target_arch = "bpf"))]
pub fn data(fixed: bool, n: usize, offset: i64, init: &[u8]) -> Vec<u8> {
    let shift = offset.unsigned_abs() as usize;
    assert_eq!(init.len(), n + shift);
    let (dst, src) = if offset < 0 { (0, shift) } else { (shift, 0) };
    let mut expected = init.to_vec();
    expected.copy_within(src..src + n, dst);
    let mut payload = header(n, fixed);
    slot(&mut payload, offset as u64);
    buf(&mut payload, init);
    buf(&mut payload, &expected);
    encode("memmove", MODE_EXACT, &payload)
}

/// Lengths of the `fwd_<n>` and `bwd_<n>` scenarios. They include each inline
/// threshold and the length above it, which const checks enforce.
pub const DYN_LENGTHS: [usize; 7] = [0, 1, 2, 3, 8, 32, 128];

#[cfg(target_arch = "bpf")]
const _: () = assert!(
    super::mem::straddles(
        &DYN_LENGTHS,
        solana_compiler_builtins::INLINE_MEMMOVE_FORWARD_THRESHOLD
    ),
    "the fwd_<n> scenarios must include INLINE_MEMMOVE_FORWARD_THRESHOLD - 1, itself and + 1"
);

#[cfg(target_arch = "bpf")]
const _: () = assert!(
    super::mem::straddles(
        &DYN_LENGTHS,
        solana_compiler_builtins::INLINE_MEMMOVE_BACKWARD_THRESHOLD
    ),
    "the bwd_<n> scenarios must include INLINE_MEMMOVE_BACKWARD_THRESHOLD - 1, itself and + 1"
);

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    let fwd = DYN_LENGTHS.map(|n| (name(format!("fwd_{n}")), false, n, -1));
    let bwd = DYN_LENGTHS.map(|n| (name(format!("bwd_{n}")), false, n, 1));
    let fixed = FIXED_LENGTHS.map(|n| (name(format!("fixed_{n}")), true, n, 1));
    fwd.into_iter()
        .chain(bwd)
        .chain(fixed)
        .map(|(name, fixed, n, offset)| Scenario {
            name,
            data: data(fixed, n, offset, &pattern(n + 1, 1)),
        })
        .collect()
}

/// Random length (a quarter of them on the fixed path), offset in `-8..=8`
/// and bytes.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (n, fixed) = draw_n(rng);
    let offset = rng.below(17) as i64 - 8;
    let init = random_bytes(rng, n + offset.unsigned_abs() as usize);
    data(fixed, n, offset, &init)
}

#[cfg(test)]
mod tests {
    use super::{super::mem::*, *};

    #[test]
    fn scenario_names() {
        let ns: &[usize] = &[0, 1, 2, 3, 8, 32, 128];
        assert_eq!(
            names_of(scenarios()),
            expected_names(&[("fwd_", ns), ("bwd_", ns)])
        );
    }
}
