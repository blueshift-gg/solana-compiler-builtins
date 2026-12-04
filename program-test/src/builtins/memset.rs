//! `memset`: fill `n` bytes with `c as u8`.
//!
//! Payload: `[n][sub][c][dst: n bytes][expected: n bytes]` (see
//! [`super::mem`] for `[n][sub]`, `n <= 256`); `c` is an `i32`, as `u32` bits
//! in a slot, and only its low byte counts (C semantics; the fuzzer draws all
//! 32 bits). `dst` is copied into a guarded stack scratch buffer before the
//! timed window; afterwards the buffer must hold `expected`, the guards must be
//! intact and the return value must be `dst`.
//!
//! - `dyn_<n>` (`SUB_DYN`): calls the exported `memset` symbol through a
//!   black-boxed function pointer with a runtime `n`, so it times our builtin
//!   alone (one `callx`).
//! - `fixed_<n>` (`SUB_FIXED`): calls an `#[inline(never)]` wrapper around
//!   `ptr::write_bytes` with a compile-time `n` (and a runtime fill byte),
//!   which LLVM expands inline for small `n`. It times what user code gets,
//!   wrapper call included; use it to tune the inline threshold, not to
//!   compare with `dyn_*`.

#[cfg(target_arch = "bpf")]
use {
    super::{
        measure_with,
        mem::{fixed_case, header, verdict, Scratch, SUB_DYN},
    },
    crate::wire::Reader,
    core::{ffi::c_void, hint::black_box, ptr},
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn memset(s: *mut c_void, c: i32, n: usize) -> *mut c_void;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
unsafe fn fixed<const N: usize>(dst: *mut u8, c: u8) {
    unsafe { ptr::write_bytes(dst, c, N) }
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let Some((n, sub)) = header(r) else {
        return false;
    };
    let Some(c) = r.u64().and_then(|c| u32::try_from(c).ok()) else {
        return false;
    };
    let c = c as i32;
    let (Some(init), Some(expected)) = (r.bytes(n), r.bytes(n)) else {
        return false;
    };
    let Some(mut buf) = Scratch::new(init) else {
        return false;
    };
    // Escapes the buffer, so its initialization is finished before the window.
    let buf = black_box(&raw mut buf);
    let dst = Scratch::region(buf);
    let check = |ret_ok: bool| verdict(mode, || ret_ok && unsafe { Scratch::check(buf, expected) });
    if sub == SUB_DYN {
        let f: unsafe extern "C" fn(*mut c_void, i32, usize) -> *mut c_void = black_box(memset);
        measure_with(
            r,
            (f, dst, c, n),
            |(f, d, c, n)| unsafe { f(d.cast(), c, n) },
            |ret| check(ret == dst.cast()),
        )
    } else {
        let Some(f) = fixed_case!(n, fixed, unsafe fn(*mut u8, u8)) else {
            return false;
        };
        let f = black_box(f);
        measure_with(
            r,
            (f, dst, c as u8),
            |(f, d, c)| unsafe { f(d, c) },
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

/// Instruction data filling `dst` with `c as u8`.
#[cfg(not(target_arch = "bpf"))]
pub fn data(fixed: bool, c: i32, dst: &[u8]) -> Vec<u8> {
    let mut payload = header(dst.len(), fixed);
    slot(&mut payload, u64::from(c as u32));
    buf(&mut payload, dst);
    buf(&mut payload, &vec![c as u8; dst.len()]);
    encode("memset", MODE_EXACT, &payload)
}

/// Dynamic lengths of the `dyn_<n>` scenarios. They include the inline
/// threshold and the length above it, which a const check enforces.
pub const DYN_LENGTHS: [usize; 14] = [0, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 64, 128, 256];

#[cfg(target_arch = "bpf")]
const _: () = assert!(
    super::mem::straddles(
        &DYN_LENGTHS,
        solana_compiler_builtins::INLINE_MEMSET_THRESHOLD
    ),
    "the dyn_<n> scenarios must include INLINE_MEMSET_THRESHOLD - 1, itself and + 1"
);

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    let dyns = DYN_LENGTHS.map(|n| (name(format!("dyn_{n}")), false, n));
    let fixed = FIXED_LENGTHS.map(|n| (name(format!("fixed_{n}")), true, n));
    dyns.into_iter()
        .chain(fixed)
        .map(|(name, fixed, n)| Scenario {
            name,
            data: data(fixed, 0xAB, &pattern(n, 1)),
        })
        .collect()
}

/// Random length (a quarter of them on the fixed path), random bytes and a
/// random `c` over all 32 bits.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (n, fixed) = draw_n(rng);
    let c = rng.next_u64() as i32;
    let dst = random_bytes(rng, n);
    data(fixed, c, &dst)
}

#[cfg(test)]
mod tests {
    use super::{super::mem::*, *};

    #[test]
    fn scenario_names() {
        assert_eq!(
            names_of(scenarios()),
            expected_names(&[("dyn_", &[0, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 64, 128, 256])])
        );
    }
}
