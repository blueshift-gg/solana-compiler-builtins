//! `memcmp`: three-way comparison of `n` bytes.
//!
//! Payload: `[n][sub][a: n bytes][b: n bytes][expected]` (see [`super::mem`]
//! for `[n][sub]`, `n <= 256`); `expected` is the host's `a.cmp(b)` as
//! -1/0/1 in a slot. Only the sign of the result is checked:
//! `sign(memcmp(a, b, n)) == expected`. The buffers are read in place.
//!
//! - `eq_<n>`, `ne_first_<n>` (first byte differs, `a < b`), `ne_last_<n>`
//!   (last byte differs, `a > b`) (`SUB_DYN`): call the exported `memcmp`
//!   symbol through a black-boxed function pointer with a runtime `n`, so
//!   they time our builtin alone (one `callx`).
//! - `fixed_<n>` (`SUB_FIXED`, equal buffers): call an `#[inline(never)]`
//!   wrapper around `<[u8]>::cmp` with a compile-time `n`, which LLVM expands
//!   inline. It times what user code gets, wrapper call and `Ordering`
//!   conversion included; use it to tune the inline threshold, not to compare
//!   with the dynamic scenarios.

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
    fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
unsafe fn fixed<const N: usize>(a: *const u8, b: *const u8) -> i32 {
    unsafe { slice::from_raw_parts(a, N).cmp(slice::from_raw_parts(b, N)) as i32 }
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
    let (a, b) = (a.as_ptr(), b.as_ptr());
    let check = move |ret: i32| verdict(mode, || i64::from(ret.signum()) == expected);
    if sub == SUB_DYN {
        let f: unsafe extern "C" fn(*const c_void, *const c_void, usize) -> i32 = black_box(memcmp);
        measure_with(
            r,
            (f, a, b, n),
            |(f, a, b, n)| unsafe { f(a.cast(), b.cast(), n) },
            check,
        )
    } else {
        let Some(f) = fixed_case!(n, fixed, unsafe fn(*const u8, *const u8) -> i32) else {
            return false;
        };
        let f = black_box(f);
        measure_with(r, (f, a, b), |(f, a, b)| unsafe { f(a, b) }, check)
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
    encode("memcmp", MODE_EXACT, &cmp_payload(n, fixed, a, b))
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
