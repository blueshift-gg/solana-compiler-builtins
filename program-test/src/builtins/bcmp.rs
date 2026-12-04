//! `bcmp`: equality of `n` bytes (zero exactly when equal).
//!
//! Payload: the `memcmp` payload, `[n][sub][a: n bytes][b: n bytes]
//! [expected]` (see [`super::mem`] for `[n][sub]`, `n <= 256`), with
//! `expected` the host's `a.cmp(b)` as -1/0/1 in a slot. Only equality is
//! checked: `(bcmp(a, b, n) == 0) == (expected == 0)`. The buffers are read
//! in place.
//!
//! - `eq_<n>`, `ne_first_<n>`, `ne_last_<n>` (`SUB_DYN`): call the exported
//!   `bcmp` symbol through a black-boxed function pointer with a runtime `n`,
//!   so they time our builtin alone (one `callx`).
//! - `fixed_<n>` (`SUB_FIXED`, equal buffers): call an `#[inline(never)]`
//!   wrapper around `<[u8]>::eq` with a compile-time `n`, which LLVM expands
//!   inline for small `n` (and otherwise lowers to a `bcmp` call). It times
//!   what user code gets, wrapper call included; use it to tune the inline
//!   threshold, not to compare with the dynamic scenarios.

#[cfg(target_arch = "bpf")]
use {
    super::{
        measure_with,
        mem::{fixed_case, header, verdict, SUB_DYN},
    },
    crate::wire::Reader,
    core::{ffi::c_void, hint::black_box, slice},
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn bcmp(a: *const c_void, b: *const c_void, n: usize) -> i32;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
unsafe fn fixed<const N: usize>(a: *const u8, b: *const u8) -> bool {
    unsafe { slice::from_raw_parts(a, N) == slice::from_raw_parts(b, N) }
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let Some((n, sub)) = header(r) else {
        return false;
    };
    let (Some(a), Some(b), Some(expected)) = (r.bytes(n), r.bytes(n), r.u64()) else {
        return false;
    };
    let expected = expected as i64;
    if !(-1..=1).contains(&expected) {
        return false;
    }
    let equal = expected == 0;
    let (a, b) = (a.as_ptr(), b.as_ptr());
    if sub == SUB_DYN {
        let f: unsafe extern "C" fn(*const c_void, *const c_void, usize) -> i32 = black_box(bcmp);
        measure_with(
            r,
            (f, a, b, n),
            |(f, a, b, n)| unsafe { f(a.cast(), b.cast(), n) },
            |ret| verdict(mode, || (ret == 0) == equal),
        )
    } else {
        let Some(f) = fixed_case!(n, fixed, unsafe fn(*const u8, *const u8) -> bool) else {
            return false;
        };
        let f = black_box(f);
        measure_with(
            r,
            (f, a, b),
            |(f, a, b)| unsafe { f(a, b) },
            |eq| verdict(mode, || eq == equal),
        )
    }
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::mem::{cmp_fuzz, cmp_payload, cmp_scenarios},
    crate::{
        host::{encode, rng::Rng, Scenario},
        wire::MODE_EXACT,
    },
};

#[cfg(not(target_arch = "bpf"))]
pub fn data(n: usize, fixed: bool, a: &[u8], b: &[u8]) -> Vec<u8> {
    encode("bcmp", MODE_EXACT, &cmp_payload(n, fixed, a, b))
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    cmp_scenarios(data)
}

/// Random length (a quarter of them on the fixed path) and bytes; equal half
/// of the time.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    cmp_fuzz(rng, data)
}

#[cfg(target_arch = "bpf")]
const _: () = assert!(
    super::mem::straddles(
        &super::mem::CMP_LENGTHS,
        solana_compiler_builtins::INLINE_MEMCMP_THRESHOLD
    ),
    "the eq_/ne_ scenarios must include INLINE_MEMCMP_THRESHOLD - 1, itself and + 1"
);
