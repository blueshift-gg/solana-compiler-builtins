//! `__gtdf2`: f64 comparison, `a > b`.
//!
//! Payload: `[a: f64][b: f64][expected: u64]`, one slot each; `expected` is
//! the host's `a > b` widened to 0 or 1. Only the libgcc contract is
//! checked, not the exact return value: the result is `> 0` exactly when `a > b`. The
//! predicate is evaluated outside the timed window (the [`Ret`] wrapper
//! compares it in `PartialEq`). `run` calls the `__gtdf2` symbol directly through a
//! black-boxed function pointer, so the Rust operator's own instructions stay
//! out of the timed window and LTO cannot inline the call.
//!
//! `vec_NN` are the vectors of the former `test_gtdf2`, numbered by their
//! position there; a vector that coincides with a named scenario carries its
//! name instead.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

/// The raw return value; equal when the predicate agrees.
#[cfg(target_arch = "bpf")]
struct Ret(i64);

#[cfg(target_arch = "bpf")]
impl PartialEq for Ret {
    fn eq(&self, other: &Self) -> bool {
        (self.0 > 0) == (other.0 > 0)
    }
}

#[cfg(target_arch = "bpf")]
impl super::Checked for Ret {}

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __gtdf2(a: f64, b: f64) -> i64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.f64(), r.f64(), r.u8()) else {
        return false;
    };
    let cmp: unsafe extern "C" fn(f64, f64) -> i64 = core::hint::black_box(__gtdf2);
    // Any value on the right side of the predicate stands for the bool.
    let expected = Ret(if expected == 1 { 1 } else { 0 });
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| Ret(unsafe { cmp(a, b) }),
        expected,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{cmp_fuzz, cmp_scenarios, CmpRow, MIN_SUB, QNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
fn op(a: f64, b: f64) -> bool {
    a > b
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    cmp_scenarios("gtdf2", op, &rows())
}

/// `a, b` from the `f64class` draw (`b = a` one time in eight); the expected
/// answer is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    cmp_fuzz("gtdf2", op, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<CmpRow> {
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    vec![
        ("gt", 2.0, 1.0, true),
        ("eq", 1.0, 1.0, false),
        ("lt", 1.0, 2.0, false),
        ("both_neg", -1.0, -2.0, true),
        ("vec_05", -2.0, -1.0, false),
        ("vec_06", -1.0, -1.0, false),
        ("signed_zeros", 0.0, -0.0, false),
        ("vec_08", -0.0, 0.0, false),
        ("vec_09", 1.0, -1.0, true),
        ("vec_10", -1.0, 1.0, false),
        ("inf", inf, f64::MAX, true),
        ("vec_12", inf, inf, false),
        ("vec_13", ninf, ninf, false),
        ("vec_14", inf, ninf, true),
        ("vec_15", ninf, inf, false),
        ("vec_16", f64::MIN_POSITIVE, 0.0, true),
        ("vec_17", MIN_SUB, 0.0, true),
        ("nan", QNAN, 1.0, false),
        ("vec_19", 1.0, QNAN, false),
        ("vec_20", QNAN, QNAN, false),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::check;

    #[test]
    fn known_answers() {
        check::cmp_known_answers(op, &rows());
    }

    #[test]
    fn scenario_names() {
        check::cmp_named(
            &rows(),
            &["lt", "eq", "gt", "both_neg", "signed_zeros", "inf", "nan"],
        );
    }
}
