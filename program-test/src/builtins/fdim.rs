//! `fdim`: f64 positive difference (`abs_sub`, C's `fdim`).
//!
//! Payload: `[a: f64][b: f64][expected: f64]`, one slot each. The expected
//! result is [`fdim`] (IEEE 754-2019, `-0 < +0`); it matches bit-exactly
//! (including the sign of zero) unless it is a NaN, in which case any NaN
//! matches (`MODE_NAN`). `run` calls the `fdim` symbol directly through a
//! black-boxed function pointer, so the Rust method's own instructions stay
//! out of the timed window and LTO cannot inline the call.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_binary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fdim(a: f64, b: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let op: unsafe extern "C" fn(f64, f64) -> f64 = core::hint::black_box(fdim);
    measure_f64_binary(mode, r, move |(a, b)| unsafe { op(a, b) })
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{binary_scenarios, f, Row, MIN_SUB, QNAN, SNAN},
    minmax::{self, fdim},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    binary_scenarios("fdim", fdim, &rows())
}

/// `a, b` from [`minmax::fuzz`]; the expected result is [`fdim`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    minmax::fuzz("fdim", fdim, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    vec![
        ("gt", 3.5, 2.0, Some(0x3FF8_0000_0000_0000)),
        ("lt", 2.0, 3.5, Some(0)),
        ("eq", 1.5, 1.5, Some(0)),
        ("both_neg", -1.0, -2.0, Some(0x3FF0_0000_0000_0000)),
        ("both_neg_rev", -2.0, -1.0, Some(0)),
        ("mixed_sign", 1.0, -1.0, Some(0x4000_0000_0000_0000)),
        ("mixed_sign_rev", -1.0, 1.0, Some(0)),
        ("zeros", 0.0, -0.0, Some(0)),
        ("zeros_rev", -0.0, 0.0, Some(0)),
        ("neg_zeros", -0.0, -0.0, Some(0)),
        ("min_sub", MIN_SUB, 0.0, Some(1)),
        ("rounded", 1.0, f(0x3C90_0000_0000_0001), Some(0x3FEF_FFFF_FFFF_FFFF)),
        ("overflow_inf", f64::MAX, f64::MIN, Some(0x7FF0_0000_0000_0000)),
        ("inf", inf, ninf, Some(0x7FF0_0000_0000_0000)),
        ("inf_inf", inf, inf, Some(0)),
        ("ninf_lt", ninf, 1.0, Some(0)),
        ("nan", QNAN, 1.0, Some(0x7FF8_0000_0000_0000)),
        ("nan_right", -1.0, QNAN, Some(0x7FF8_0000_0000_0000)),
        ("snan", SNAN, ninf, Some(0x7FF8_0000_0000_0000)),
        ("neg_nan_right", inf, -QNAN, Some(0x7FF8_0000_0000_0000)),
        // `__subdf3`'s worst input: __adddf3 at its costliest (236) after the
        // comparisons (15), the bound 251; and the same on two negative operands,
        // where __adddf3 swaps them (234 after 17).
        ("worst_cu", f(0x0008_0000_0000_0001), f(0x0004_0000_0000_0000), None),
        ("worst_cu_neg", f(0x8004_0000_0000_0000), f(0x8008_0000_0000_0001), None),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::check;

    #[test]
    fn known_answers() {
        check::known_answers(fdim, &rows());
    }
}
