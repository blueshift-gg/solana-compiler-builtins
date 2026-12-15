//! `fmaximum_num`: f64 `max` (IEEE 754-2019 `maximumNumber`).
//!
//! Payload: `[a: f64][b: f64][expected: f64]`, one slot each. The expected
//! result is [`maximum_num`] (IEEE 754-2019, `-0 < +0`); it matches bit-exactly
//! (including the sign of zero) unless it is a NaN, in which case any NaN
//! matches (`MODE_NAN`). `run` calls the `fmaximum_num` symbol directly through a
//! black-boxed function pointer, so the Rust method's own instructions stay
//! out of the timed window and LTO cannot inline the call.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_binary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fmaximum_num(a: f64, b: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let op: unsafe extern "C" fn(f64, f64) -> f64 = core::hint::black_box(fmaximum_num);
    measure_f64_binary(mode, r, move |(a, b)| unsafe { op(a, b) })
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{binary_scenarios, f, Row, MIN_SUB, QNAN, SNAN},
    minmax::{self, maximum_num},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    binary_scenarios("fmaximum_num", maximum_num, &rows())
}

/// `a, b` from [`minmax::fuzz`]; the expected result is [`maximum_num`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    minmax::fuzz("fmaximum_num", maximum_num, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    vec![
        ("lt", 1.0, 2.0, Some(0x4000_0000_0000_0000)),
        ("gt", 2.0, 1.0, Some(0x4000_0000_0000_0000)),
        ("eq", 1.5, 1.5, Some(0x3FF8_0000_0000_0000)),
        ("both_neg", -1.0, -2.0, Some(0xBFF0_0000_0000_0000)),
        ("both_neg_rev", -2.0, -1.0, Some(0xBFF0_0000_0000_0000)),
        ("mixed_sign", 1.0, -1.0, Some(0x3FF0_0000_0000_0000)),
        ("mixed_sign_rev", -1.0, 1.0, Some(0x3FF0_0000_0000_0000)),
        ("zeros", 0.0, -0.0, Some(0)),
        ("zeros_rev", -0.0, 0.0, Some(0)),
        ("pos_zeros", 0.0, 0.0, Some(0)),
        ("neg_zeros", -0.0, -0.0, Some(0x8000_0000_0000_0000)),
        ("min_sub", -MIN_SUB, -0.0, Some(0x8000_0000_0000_0000)),
        ("inf", inf, ninf, Some(0x7FF0_0000_0000_0000)),
        ("ninf_min", ninf, f64::MIN, Some(0xFFEF_FFFF_FFFF_FFFF)),
        ("nan", QNAN, 1.0, Some(0x3FF0_0000_0000_0000)),
        ("nan_right", -1.0, QNAN, Some(0xBFF0_0000_0000_0000)),
        ("nan_both", QNAN, f(0xFFF8_0000_0000_0001), Some(0x7FF8_0000_0000_0000)),
        ("snan", SNAN, ninf, Some(0xFFF0_0000_0000_0000)),
        ("neg_nan_right", ninf, -QNAN, Some(0xFFF0_0000_0000_0000)),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::check;

    #[test]
    fn known_answers() {
        check::known_answers(maximum_num, &rows());
    }
}
