//! `fma`: f64 fused multiply-add (`f64::mul_add`), `x · y + z` rounded once.
//!
//! Payload: `[x][y][z][expected]`, one slot each. The expected result is
//! [`reference`]: the host's `f64::mul_add`; it matches bit-exactly
//! (including the sign of zero) unless it is a NaN, in which case any NaN
//! matches (`MODE_NAN`). `run` calls the `fma` symbol directly through a
//! black-boxed function pointer, so LTO cannot inline the call.

#[cfg(target_arch = "bpf")]
use {
    super::{measure, Bits},
    crate::wire::Reader,
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fma(x: f64, y: f64, z: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(x), Some(y), Some(z), Some(expected)) = (r.f64(), r.f64(), r.f64(), r.f64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(f64, f64, f64) -> f64 = core::hint::black_box(fma);
    measure(
        mode,
        r,
        (x, y, z),
        move |(x, y, z)| Bits(unsafe { op(x, y, z) }.to_bits()),
        Bits(expected.to_bits()),
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{data, draw, f, mode_for, MAX_SUB, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

/// The builtin's result: the host's `mul_add` (a correctly rounded fused
/// multiply-add on every IEEE host).
#[cfg(not(target_arch = "bpf"))]
pub fn reference(x: f64, y: f64, z: f64) -> f64 {
    x.mul_add(y, z)
}

#[cfg(not(target_arch = "bpf"))]
fn fma_data(x: f64, y: f64, z: f64) -> Vec<u8> {
    let expected = reference(x, y, z);
    data("fma", mode_for(expected), &[x, y, z], expected)
}

/// `(scenario name, x, y, z)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, f64, f64, f64)> {
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    let eps = f64::EPSILON;
    let min = f64::MIN_POSITIVE;
    vec![
        ("one", 1.0, 1.0, 1.0),
        ("normal", 1.5, 2.25, -0.75),
        ("pi", std::f64::consts::PI, std::f64::consts::E, 1.0),
        ("z_dominates", 1e-200, 1e-200, 1.0),
        ("product_dominates", 1e200, 1e100, 1.0),
        ("far_below", 1.0, 1.0, 1e-300),
        ("far_above", 1e-300, 1.0, 1.0),
        // `(1 + ε)(1 - ε) - 1 = -ε²`, which a separate multiply rounds away.
        ("fused", 1.0 + eps, 1.0 - eps, -1.0),
        ("cancel_exact", 3.0, 5.0, -15.0),
        ("neg_cancel_exact", -3.0, 5.0, 15.0),
        ("cancel_neg", 1.5, 1.5, -3.0),
        // The product's low half alone: `(1 + 2^-52)^2 - (1 + 2^-51) = 2^-104`.
        ("cancel_low", 1.0 + eps, 1.0 + eps, -(1.0 + 2.0 * eps)),
        // A product just off a midpoint: the sticky bit decides.
        ("tie_even", 1.0 + eps, 1.0, f(0x3CA0_0000_0000_0000)),
        ("tie_odd", 1.0 + 2.0 * eps, 1.0, f(0x3CA0_0000_0000_0000)),
        ("above_tie", 1.0 + eps, 1.0, f(0x3CA0_0000_0000_0001)),
        ("below_tie", 1.0 + eps, 1.0, f(0x3C9F_FFFF_FFFF_FFFF)),
        ("sticky_above", 1.0 + eps, 1.0 + eps, f(0x3CA0_0000_0000_0000)),
        ("sticky_below", 1.0 + eps, 1.0 - eps, f(0x3CA0_0000_0000_0000)),
        ("overflow", f64::MAX, 2.0, 0.0),
        ("overflow_z", f64::MAX, 1.0, f64::MAX),
        ("max", f64::MAX, 1.0, 0.0),
        ("neg_overflow", f64::MAX, -2.0, -1.0),
        ("min_normal", min, 1.0, 0.0),
        ("sub_result", min, 0.5, 0.0),
        ("sub_round", min, 1.0 / 3.0, MIN_SUB),
        ("sub_cancel", min, 1.0, -min * (1.0 - eps)),
        ("underflow_zero", MIN_SUB, 0.25, 0.0),
        ("underflow_neg_zero", -MIN_SUB, 0.25, 0.0),
        ("underflow_half", MIN_SUB, 0.5, 0.0),
        ("underflow_above_half", MIN_SUB, 0.5 + eps, 0.0),
        ("sub_operands", MAX_SUB, MAX_SUB, MIN_SUB),
        ("sub_x", MIN_SUB, 1e300, -1e-15),
        ("sub_y", 3.0, MAX_SUB, MIN_SUB),
        ("sub_z", 1e-200, 1e-200, MAX_SUB),
        ("sub_z_cancel", min, 0.75, -f(0x000C_0000_0000_0001)),
        ("tiny_product", MIN_SUB, MIN_SUB, 1.0),
        ("tiny_product_neg", MIN_SUB, -MIN_SUB, min),
        ("zero_z", 1.5, 1.5, 0.0),
        ("neg_zero_z", 1.5, -1.5, -0.0),
        ("zero_x", 0.0, 5.0, 2.0),
        ("zero_y", 5.0, -0.0, -2.0),
        ("zeros", 0.0, 1.0, 0.0),
        ("zeros_neg", -0.0, 1.0, -0.0),
        ("zeros_mixed", -0.0, 1.0, 0.0),
        ("zeros_neg_product", -1.0, 0.0, -0.0),
        ("zero_x_sub_z", 0.0, 5.0, MIN_SUB),
        ("inf_x", inf, 2.0, 1.0),
        ("inf_y", -2.0, inf, 1.0),
        ("inf_z", 2.0, 3.0, ninf),
        ("inf_inf", inf, inf, inf),
        ("inf_minus_inf", inf, 1.0, ninf),
        ("inf_times_zero", inf, 0.0, 1.0),
        ("zero_times_inf", -0.0, ninf, 1.0),
        ("inf_times_zero_nan_z", inf, 0.0, QNAN),
        ("nan_x", QNAN, 1.0, 1.0),
        ("nan_y", 1.0, QNAN, 1.0),
        ("nan_z", 1.0, 1.0, QNAN),
        ("snan_z", 0.0, inf, SNAN),
        ("neg_nan", f(0xFFF8_0000_0000_0001), 1.0, 1.0),
        // The costliest input: a subnormal `z` and a product whose significand
        // is `m_z·2^72 - 1`, 2^72 below `z`'s last bit (the special-operand
        // path, the product shifted into the low word, the negated difference
        // cancelling to its last bit: every normalization step and the
        // subnormal rounding, to `-0`).
        ("worst_cu", f(0x1F62_5A23_D31F_A3DF), f(0x1F60_6D9D_3806_27E1), f(0x8000_0001_2D7D_E3BF)),
        // A product far below a subnormal `z`'s last bit: only the sticky bit
        // is left after the shift.
        ("sticky_only", f(0x0010_0000_0000_0000), f(0x3810_0000_0000_0000), -0.0),
        // `z` far below the product: shifted into the low word past 64 bits.
        ("z_far_below", 1.0, 1.0, f(0x3800_0000_0000_0001)),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, x, y, z)| Scenario {
            name,
            data: fma_data(x, y, z),
        })
        .collect()
}

/// `x`, `y` from the `f64class` draw; one time in three `z` is near `-x·y`
/// (a cancellation), one time in eight `z` is near a rounding midpoint of
/// `x·y`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (x, y) = (draw(rng), draw(rng));
    let z = match rng.below(24) {
        0..8 => {
            let p = -(x * y);
            let d = rng.below(9) as i64 - 4;
            f((p.to_bits() as i64).wrapping_add(d) as u64)
        }
        8..11 => {
            // Half an ulp of the rounded product, give or take one.
            let p = (x * y).abs().to_bits();
            let e = (p >> 52).saturating_sub(53);
            let d = rng.below(3);
            f((e << 52).wrapping_add(d).wrapping_sub(1) & !(1 << 63) | (rng.bool() as u64) << 63)
        }
        _ => draw(rng),
    };
    fma_data(x, y, z)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let eps = f64::EPSILON;
        assert_eq!(reference(1.0 + eps, 1.0 - eps, -1.0), -eps * eps);
        assert!(reference(f64::INFINITY, 0.0, 1.0).is_nan());
        assert_eq!(reference(-0.0, 1.0, -0.0).to_bits(), 1 << 63);
        assert_eq!(reference(-0.0, 1.0, 0.0).to_bits(), 0);
        assert_eq!(reference(3.0, 5.0, -15.0).to_bits(), 0);
        assert_eq!(reference(MIN_SUB, 0.5, 0.0).to_bits(), 0);
        assert_eq!(reference(MIN_SUB, 0.5 + eps, 0.0).to_bits(), 1);
    }
}
