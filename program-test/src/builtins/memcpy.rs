//! `memcpy`: copy `n` bytes between disjoint buffers.
//!
//! Payload: `[n][sub][src: n bytes][dst: n bytes][expected: n bytes]` (see
//! [`super::mem`] for `[n][sub]`, `n <= 256`). `dst` is copied into a guarded
//! stack scratch buffer before the timed window; afterwards the buffer must
//! hold `expected` (the host's `src`), the guards must be intact and the
//! return value must be `dst`.
//!
//! - `dyn_<n>` (`SUB_DYN`): calls the exported `memcpy` symbol through a
//!   black-boxed function pointer with a runtime `n`, so it times our builtin
//!   alone (one `callx`).
//! - `same_ptr_<n>` (`SUB_SAME`): as `dyn_<n>`, but with `src == dst` (the
//!   payload's `src` equals `dst` and `expected`). `memcpy` does not allow
//!   equal pointers. The scenarios ([`SAME_LENGTHS`]) are inline lengths,
//!   where they happen to work. Above the inline threshold the call aborts
//!   in `sol_memcpy_` ("Overlapping copy"): those cases ([`faults`]) are not
//!   scenarios (no CU line) but are checked to abort, by `tests/cu.rs`,
//!   `xtask extract --verify` and `xtask difftest`.
//! - `fixed_<n>` (`SUB_FIXED`): calls an `#[inline(never)]` wrapper around
//!   `ptr::copy_nonoverlapping` with a compile-time `n`, which LLVM expands
//!   inline for small `n` (and otherwise lowers to a `memcpy` call). It times
//!   what user code gets, wrapper call included; use it to tune the inline
//!   threshold, not to compare with `dyn_*`.

#[cfg(target_arch = "bpf")]
use {
    super::{
        measure_with,
        mem::{fixed_case, header_in, verdict, Scratch, SUB_DYN, SUB_FIXED, SUB_SAME},
    },
    crate::wire::Reader,
    core::{ffi::c_void, hint::black_box, ptr},
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
unsafe fn fixed<const N: usize>(dst: *mut u8, src: *const u8) {
    unsafe { ptr::copy_nonoverlapping(src, dst, N) }
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let Some((n, sub)) = header_in(r, &[SUB_DYN, SUB_FIXED, SUB_SAME]) else {
        return false;
    };
    let (Some(src), Some(init), Some(expected)) = (r.bytes(n), r.bytes(n), r.bytes(n)) else {
        return false;
    };
    let Some(mut buf) = Scratch::new(init) else {
        return false;
    };
    // Escapes the buffer, so its initialization is finished before the window.
    let buf = black_box(&raw mut buf);
    let dst = Scratch::region(buf);
    let src = src.as_ptr();
    let check = |ret_ok: bool| verdict(mode, || ret_ok && unsafe { Scratch::check(buf, expected) });
    if sub == SUB_DYN || sub == SUB_SAME {
        let f: unsafe extern "C" fn(*mut c_void, *const c_void, usize) -> *mut c_void =
            black_box(memcpy);
        let src = if sub == SUB_SAME {
            dst.cast_const()
        } else {
            src
        };
        measure_with(
            r,
            (f, dst, src, n),
            |(f, d, s, n)| unsafe { f(d.cast(), s.cast(), n) },
            |ret| check(ret == dst.cast()),
        )
    } else {
        let Some(f) = fixed_case!(n, fixed, unsafe fn(*mut u8, *const u8)) else {
            return false;
        };
        let f = black_box(f);
        measure_with(
            r,
            (f, dst, src),
            |(f, d, s)| unsafe { f(d, s) },
            |()| check(true),
        )
    }
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::mem::{
        buf, draw_n, header, header_sub, name, pattern, random_bytes, FIXED_LENGTHS, SUB_SAME,
    },
    crate::{
        host::{encode, rng::Rng, Scenario},
        wire::MODE_EXACT,
    },
};

/// Instruction data copying `src` over `dst` (`src.len() == dst.len()`).
#[cfg(not(target_arch = "bpf"))]
pub fn data(fixed: bool, src: &[u8], dst: &[u8]) -> Vec<u8> {
    assert_eq!(src.len(), dst.len());
    let mut payload = header(src.len(), fixed);
    for b in [src, dst, src] {
        buf(&mut payload, b);
    }
    encode("memcpy", MODE_EXACT, &payload)
}

/// Instruction data for a `SUB_SAME` call: copying `buf` onto itself.
#[cfg(not(target_arch = "bpf"))]
pub fn data_same(bytes: &[u8]) -> Vec<u8> {
    let mut payload = header_sub(bytes.len(), SUB_SAME);
    for _ in 0..3 {
        buf(&mut payload, bytes);
    }
    encode("memcpy", MODE_EXACT, &payload)
}

/// Lengths of the `same_ptr_<n>` scenarios: at most the inline threshold, so
/// the copy onto itself is done inline and succeeds.
pub const SAME_LENGTHS: [usize; 2] = [1, 2];

/// Lengths of the `same_ptr_<n>` [`faults`]: above the inline threshold, so
/// `memcpy` forwards to `sol_memcpy_`, which rejects `dst == src`.
pub const SAME_FAULT_LENGTHS: [usize; 3] = [3, 33, 256];

/// Dynamic lengths of the `dyn_<n>` scenarios. They include the inline
/// threshold and the length above it, which a const check enforces.
pub const DYN_LENGTHS: [usize; 14] = [0, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 64, 128, 256];

#[cfg(target_arch = "bpf")]
const _: () = assert!(
    super::mem::straddles(
        &DYN_LENGTHS,
        solana_compiler_builtins::INLINE_MEMCPY_THRESHOLD
    ),
    "the dyn_<n> scenarios must include INLINE_MEMCPY_THRESHOLD - 1, itself and + 1"
);

#[cfg(target_arch = "bpf")]
const _: () = {
    let t = solana_compiler_builtins::INLINE_MEMCPY_THRESHOLD;
    let mut i = 0;
    while i < SAME_LENGTHS.len() {
        assert!(
            SAME_LENGTHS[i] <= t,
            "same_ptr_<n> scenarios must be inline"
        );
        i += 1;
    }
    let mut i = 0;
    while i < SAME_FAULT_LENGTHS.len() {
        assert!(
            SAME_FAULT_LENGTHS[i] > t,
            "same_ptr_<n> faults must reach sol_memcpy_"
        );
        i += 1;
    }
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    let dyns = DYN_LENGTHS.map(|n| (name(format!("dyn_{n}")), false, n));
    let fixed = FIXED_LENGTHS.map(|n| (name(format!("fixed_{n}")), true, n));
    let same = SAME_LENGTHS.map(|n| Scenario {
        name: name(format!("same_ptr_{n}")),
        data: data_same(&pattern(n, 200)),
    });
    dyns.into_iter()
        .chain(fixed)
        .map(|(name, fixed, n)| Scenario {
            name,
            data: data(fixed, &pattern(n, 1), &pattern(n, 200)),
        })
        .chain(same)
        .collect()
}

/// The `same_ptr_<n>` calls that abort: `src == dst` with `n` above the
/// inline threshold, which `sol_memcpy_` rejects ("Overlapping copy"). Not
/// [`scenarios`]: they have no CU and no result. `tests/cu.rs` checks that
/// each aborts with that error, `xtask extract --verify` that the Lean model
/// and the reference VM fault alike on the direct call, and `xtask difftest`
/// that they agree on the whole run.
#[cfg(not(target_arch = "bpf"))]
pub fn faults() -> Vec<Scenario> {
    SAME_FAULT_LENGTHS
        .map(|n| Scenario {
            name: name(format!("same_ptr_{n}")),
            data: data_same(&pattern(n, 200)),
        })
        .into()
}

/// Random length (a quarter of them on the fixed path) and random bytes.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (n, fixed) = draw_n(rng);
    let src = random_bytes(rng, n);
    let dst = random_bytes(rng, n);
    data(fixed, &src, &dst)
}

#[cfg(test)]
mod tests {
    use super::{super::mem::*, *};

    #[test]
    fn scenario_names() {
        assert_eq!(
            names_of(scenarios()),
            expected_names(&[
                ("dyn_", &[0, 1, 2, 3, 7, 8, 9, 16, 31, 32, 33, 64, 128, 256]),
                ("same_ptr_", &[1, 2]),
            ])
        );
        assert_eq!(
            names_of(faults()),
            ["same_ptr_256", "same_ptr_3", "same_ptr_33"]
        );
    }
}
