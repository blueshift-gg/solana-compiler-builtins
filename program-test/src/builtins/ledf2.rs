//! `__ledf2`: f64 comparison, the libcall of `<=`.
//!
//! Payload: `[a: f64][b: f64][expected: i64]`, one slot each; `expected` is
//! the exact result as compiler-builtins defines it ([`le_result`]: `-1`,
//! `0`, `1` for `<`, `==`, `>`, and `1` if either operand is NaN), compared
//! exactly, so the scenarios pin the value and not only the predicate
//! (`r <= 0` exactly when `a <= b`). `__ledf2`, `__ltdf2`, `__eqdf2` and
//! `__nedf2` share one body and one scenario table ([`le_rows`]). `run`
//! calls the `__ledf2` symbol directly through a black-boxed function
//! pointer, so the Rust operator's own instructions stay out of the timed
//! window and LTO cannot inline the call.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __ledf2(a: f64, b: f64) -> i64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.f64(), r.f64(), r.u64()) else {
        return false;
    };
    let cmp: unsafe extern "C" fn(f64, f64) -> i64 = core::hint::black_box(__ledf2);
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| unsafe { cmp(a, b) } as u64,
        expected,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{cmp_exact_fuzz, cmp_exact_scenarios, le_result, le_rows},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    cmp_exact_scenarios("ledf2", le_result, &le_rows())
}

/// `a, b` from the `f64class` draw (`b = a` one time in eight); the expected
/// result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    cmp_exact_fuzz("ledf2", le_result, rng)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::check;

    #[test]
    fn known_answers() {
        check::cmp_exact_known_answers(le_result, &le_rows());
    }

    /// The exact result answers the caller's predicate: `r <= 0` iff `a <= b`.
    #[test]
    fn predicate() {
        for (name, a, b, _) in le_rows() {
            let r = le_result(a, b);
            assert_eq!(r <= 0, a <= b, "{name}");
        }
    }
}
