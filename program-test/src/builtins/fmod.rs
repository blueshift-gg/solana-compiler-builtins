//! `fmod`: the f64 remainder `x - trunc(x / y) * y`, exact, with the sign of
//! `x` (Rust's `%`; also `rem_euclid` and `div_euclid`).
//!
//! Payload: `[x: f64][y: f64][expected: f64]`, one slot each. The expected
//! result is the host's `x % y`; it matches bit-exactly (including the sign
//! of zero) unless it is a NaN, in which case any NaN matches (`MODE_NAN`;
//! the builtin returns the quiet `f64::NAN`, which `float-model` checks).
//! `run` calls the `fmod` symbol directly through a black-boxed function
//! pointer, so the operator's own instructions stay out of the timed window
//! and LTO cannot inline the call.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_binary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fmod(x: f64, y: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let op: unsafe extern "C" fn(f64, f64) -> f64 = core::hint::black_box(fmod);
    measure_f64_binary(mode, r, move |(x, y)| unsafe { op(x, y) })
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{binary_data, binary_scenarios, draw, f, Row, MAX_SUB, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

/// The host's `x % y` (C's `fmod`).
#[cfg(not(target_arch = "bpf"))]
pub fn reference(x: f64, y: f64) -> f64 {
    x % y
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    binary_scenarios("fmod", reference, &rows())
}

/// A finite nonzero `f64` with a random sign, biased exponent `e` (0 for a
/// subnormal) and random fraction (nonzero if `e = 0`).
#[cfg(not(target_arch = "bpf"))]
pub fn finite(rng: &mut Rng, e: u64) -> f64 {
    let frac = match rng.below(4) {
        0 => 0,
        1 => 1 << rng.below(52),
        _ => rng.next_u64() & ((1 << 52) - 1),
    };
    let frac = if e == 0 && frac == 0 { 1 } else { frac };
    let sign = if rng.bool() { 1 << 63 } else { 0 };
    f(sign | e << 52 | frac)
}

/// Half of the draws are a pair of finite values with independent exponents
/// over the whole range (so every exponent difference, the long reductions
/// included), the other half two class draws.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (x, y) = if rng.bool() {
        let ey = rng.below(2047);
        let ex = if rng.bool() {
            rng.below(2047)
        } else {
            ey + rng.below(2047 - ey)
        };
        (finite(rng, ex), finite(rng, ey))
    } else {
        (draw(rng), draw(rng))
    };
    binary_data("fmod", reference, x, y)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    vec![
        ("int", 7.0, 3.0, Some(0x3FF0_0000_0000_0000)),
        ("neg_x", -7.0, 3.0, Some(0xBFF0_0000_0000_0000)),
        ("neg_y", 7.0, -3.0, Some(0x3FF0_0000_0000_0000)),
        ("frac", 5.5, 1.25, Some(0x3FE0_0000_0000_0000)),
        ("exact_zero", 6.0, 3.0, Some(0)),
        ("neg_exact_zero", -6.0, 3.0, Some(0x8000_0000_0000_0000)),
        ("equal", 2.5, 2.5, Some(0)),
        ("neg_equal", -2.5, -2.5, Some(0x8000_0000_0000_0000)),
        ("x_smaller", 1.5, 2.0, Some(0x3FF8_0000_0000_0000)),
        ("neg_x_smaller", -1.5, 2.0, Some(0xBFF8_0000_0000_0000)),
        ("zero", 0.0, 1.0, Some(0)),
        ("neg_zero", -0.0, 1.0, Some(0x8000_0000_0000_0000)),
        ("zero_inf", -0.0, inf, Some(0x8000_0000_0000_0000)),
        ("y_inf", 1.5, inf, Some(0x3FF8_0000_0000_0000)),
        ("y_neg_inf", -1e300, ninf, Some(0xFE37_E43C_8800_759C)),
        ("pi_mod_1", std::f64::consts::PI, 1.0, None),
        ("tau", 100.0, std::f64::consts::TAU, None),
        ("big_mod_pi", 1e300, std::f64::consts::PI, None),
        ("big_mod_1", 1e300, 1.0, Some(0)),
        ("min_sub", MIN_SUB, MIN_SUB, Some(0)),
        ("sub_sub", MAX_SUB, f(3), None),
        ("normal_sub", 1.0, f(3), None),
        ("sub_result", f(0x0010_0000_0000_0001), f(0x0010_0000_0000_0000), Some(1)),
        ("normal_result", f(0x7FEF_FFFF_FFFF_FFFF), f(0x7FE0_0000_0000_0001), None),
        ("max_min_sub", f64::MAX, MIN_SUB, Some(0)),
        ("max_max_sub", f64::MAX, MAX_SUB, None),
        ("x_inf", inf, 1.0, Some(0x7FF8_0000_0000_0000)),
        ("x_neg_inf", ninf, inf, Some(0x7FF8_0000_0000_0000)),
        ("y_zero", 1.0, 0.0, Some(0x7FF8_0000_0000_0000)),
        ("y_neg_zero", 1.0, -0.0, Some(0x7FF8_0000_0000_0000)),
        ("zero_zero", 0.0, 0.0, Some(0x7FF8_0000_0000_0000)),
        ("nan", QNAN, 1.0, Some(0x7FF8_0000_0000_0000)),
        ("nan_right", 1.0, QNAN, Some(0x7FF8_0000_0000_0000)),
        ("snan", SNAN, 1.0, Some(0x7FF8_0000_0000_0000)),
        ("snan_right", inf, SNAN, Some(0x7FF8_0000_0000_0000)),
        ("neg_nan_right", 0.0, -QNAN, Some(0x7FF8_0000_0000_0000)),
        // The costliest input (the bound's maximum, 499): exponent difference 2014
        // (22 rounds of 88 bits, 7 steps of 11), a remainder in [2^21, 2^22) (five
        // halving steps) and a normal result.
        ("worst_cu", f(0x7FEF_FFF7_F3F1_C002), f(0x0200_0000_0000_0001), None),
        // `Fmod/Worst.lean`'s kernel witness: exponent difference 10, remainder 33,
        // the bound 76 exactly.
        ("proved_bound", f(0x03AF_7C00_0000_0002), f(0x0300_0000_0000_0001), None),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::check;

    #[test]
    fn known_answers() {
        check::known_answers(reference, &rows());
    }
}
