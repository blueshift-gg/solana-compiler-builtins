//! `fmaf`: f32 fused multiply-add (`f32::mul_add`), `x · y + z` rounded once.
//!
//! Payload: `[x][y][z][expected: u64]`, one slot each; `x`, `y` and `z` are the
//! argument registers (the f32 bits in the low half, see
//! [`crate::host::f32class`]) and `expected` is [`reference`] of their low
//! halves, zero-extended, compared with the whole of `r0` (`MODE_EXACT`): the
//! host's `f32::mul_add`, or `f32::NAN` where it is a NaN. `run` calls the
//! `fmaf` symbol directly through a black-boxed function pointer that takes
//! and returns the registers as `u64`.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fmaf(x: u64, y: u64, z: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(x), Some(y), Some(z), Some(expected)) = (r.u64(), r.u64(), r.u64(), r.u64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(u64, u64, u64) -> u64 = core::hint::black_box(fmaf);
    measure(
        mode,
        r,
        (x, y, z),
        move |(x, y, z)| unsafe { op(x, y, z) },
        expected,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f32class::{draw, f, low, reg, slot, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// The builtin's result: the host's `mul_add` (a correctly rounded fused
/// multiply-add on every IEEE host), `f32::NAN` where it is a NaN.
#[cfg(not(target_arch = "bpf"))]
pub fn reference(x: f32, y: f32, z: f32) -> f32 {
    let r = x.mul_add(y, z);
    if r.is_nan() {
        f32::NAN
    } else {
        r
    }
}

#[cfg(not(target_arch = "bpf"))]
fn data(x: u64, y: u64, z: u64) -> Vec<u8> {
    let expected = reference(low(x), low(y), low(z)).to_bits() as u64;
    let payload: Vec<u8> = [x, y, z, expected]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("fmaf", MODE_EXACT, &payload)
}

/// `(scenario name, x, y, z registers)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u64, u64)> {
    let c = |x: f32, y: f32, z: f32| (reg(x, 0), reg(y, 0), reg(z, 0));
    let row = |name, (x, y, z)| (name, x, y, z);
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    let eps = f32::EPSILON;
    vec![
        row("one", c(1.0, 1.0, 1.0)),
        row("normal", c(1.5, 2.25, -0.75)),
        row("pi", c(std::f32::consts::PI, std::f32::consts::E, 1.0)),
        row("z_dominates", c(1e-20, 1e-20, 1.0)),
        row("product_dominates", c(1e20, 1e20, 1.0)),
        row("far_below", c(1.0, 1.0, 1e-30)),
        row("far_above", c(1e-30, 1.0, 1.0)),
        // `(1 + ε)(1 - ε) - 1 = -ε²`, which a separate multiply rounds away.
        row("fused", c(1.0 + eps, 1.0 - eps, -1.0)),
        row("cancel_exact", c(3.0, 5.0, -15.0)),
        row("neg_cancel_exact", c(-3.0, 5.0, 15.0)),
        row("cancel_neg", c(1.5, 1.5, -3.0)),
        // A product just off a midpoint: the sticky bit decides.
        row("tie_even", c(1.0 + eps, 1.0, f(0x3380_0000))),
        row("tie_odd", c(1.0 + 2.0 * eps, 1.0, f(0x3380_0000))),
        row("above_tie", c(1.0 + eps, 1.0, f(0x3380_0001))),
        row("below_tie", c(1.0 + eps, 1.0, f(0x337F_FFFF))),
        row("sticky_above", c(1.0 + eps, 1.0 + eps, f(0x3380_0000))),
        row("sticky_below", c(1.0 + eps, 1.0 - eps, f(0x3380_0000))),
        row("overflow", c(f32::MAX, 2.0, 0.0)),
        row("overflow_z", c(f32::MAX, 1.0, f32::MAX)),
        row("max", c(f32::MAX, 1.0, 0.0)),
        row("neg_overflow", c(f32::MAX, -2.0, -1.0)),
        row("min_normal", c(f32::MIN_POSITIVE, 1.0, 0.0)),
        row("sub_result", c(f32::MIN_POSITIVE, 0.5, 0.0)),
        row("sub_round", c(f32::MIN_POSITIVE, 1.0 / 3.0, MIN_SUB)),
        row("sub_cancel", c(f32::MIN_POSITIVE, 1.0, -f32::MIN_POSITIVE * (1.0 - eps))),
        row("underflow_zero", c(MIN_SUB, 0.25, 0.0)),
        row("underflow_neg_zero", c(-MIN_SUB, 0.25, 0.0)),
        row("underflow_half", c(MIN_SUB, 0.5, 0.0)),
        row("underflow_above_half", c(MIN_SUB, 0.5 + eps, 0.0)),
        row("sub_operands", c(MAX_SUB, MAX_SUB, MIN_SUB)),
        row("sub_x", c(MIN_SUB, 1e30, -1e-15)),
        row("sub_y", c(3.0, MAX_SUB, MIN_SUB)),
        row("sub_z", c(1e-20, 1e-20, MAX_SUB)),
        row("sub_z_cancel", c(f32::MIN_POSITIVE, 0.75, -f(0x0060_0001))),
        row("tiny_product", c(MIN_SUB, MIN_SUB, 1.0)),
        row("tiny_product_neg", c(MIN_SUB, -MIN_SUB, f32::MIN_POSITIVE)),
        row("zero_z", c(1.5, 1.5, 0.0)),
        row("neg_zero_z", c(1.5, -1.5, -0.0)),
        row("zero_x", c(0.0, 5.0, 2.0)),
        row("zero_y", c(5.0, -0.0, -2.0)),
        row("zeros", c(0.0, 1.0, 0.0)),
        row("zeros_neg", c(-0.0, 1.0, -0.0)),
        row("zeros_mixed", c(-0.0, 1.0, 0.0)),
        row("zeros_neg_product", c(-1.0, 0.0, -0.0)),
        row("zero_x_sub_z", c(0.0, 5.0, MIN_SUB)),
        row("inf_x", c(inf, 2.0, 1.0)),
        row("inf_y", c(-2.0, inf, 1.0)),
        row("inf_z", c(2.0, 3.0, ninf)),
        row("inf_inf", c(inf, inf, inf)),
        row("inf_minus_inf", c(inf, 1.0, ninf)),
        row("inf_times_zero", c(inf, 0.0, 1.0)),
        row("zero_times_inf", c(-0.0, ninf, 1.0)),
        row("inf_times_zero_nan_z", c(inf, 0.0, QNAN)),
        row("nan_x", c(QNAN, 1.0, 1.0)),
        row("nan_y", c(1.0, QNAN, 1.0)),
        row("nan_z", c(1.0, 1.0, QNAN)),
        row("snan_z", c(0.0, inf, SNAN)),
        row("neg_nan", c(f(0xFFC0_0001), 1.0, 1.0)),
        // The costliest input: a tiny product (`2^-226`) and `z = -0`, so the
        // product is the sticky bit alone (`s = 1`): every normalization step,
        // the subnormal rounding with its shift capped.
        row("worst_cu", c(f32::MIN_POSITIVE, f(0x0D80_0000), -0.0)),
        // The high halves are ignored; these return `z` itself.
        row("dirty_hi", (reg(1.5, 0xDEAD_BEEF), reg(2.0, 0xFFFF_FFFF), reg(-1.0, 0x8000_0000))),
        row("dirty_hi_zero_product", (reg(0.0, 0xFFFF_FFFF), reg(2.0, 1), reg(-3.0, 0xFFFF_FFFF))),
        row("dirty_hi_inf_z", (reg(1.0, 0x1234), reg(2.0, 0xFFFF_FFFF), reg(inf, 0xFFFF_FFFF))),
        row("dirty_hi_zeros", (reg(-0.0, 0xFFFF_FFFF), reg(1.0, 0xFFFF_FFFF), reg(-0.0, 0xFFFF_FFFF))),
        row("dirty_hi_sub", (reg(MAX_SUB, 0xFFFF_FFFF), reg(3.0, 0xFFFF_FFFF), reg(MIN_SUB, 0xFFFF_FFFF))),
        row("dirty_hi_nan", (reg(QNAN, 0xFFFF_FFFF), reg(1.0, 0xFFFF_FFFF), reg(1.0, 0xFFFF_FFFF))),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, x, y, z)| Scenario {
            name,
            data: data(x, y, z),
        })
        .collect()
}

/// `x`, `y`, `z` from the `f32class` draw; one time in three `z` is near
/// `-x·y` (a cancellation), one time in eight `z` is near a rounding
/// midpoint of `x·y`. Random high halves one time in two.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (x, y) = (draw(rng), draw(rng));
    let z = match rng.below(24) {
        0..8 => {
            let p = -(x * y);
            let d = rng.below(9) as i32 - 4;
            f((p.to_bits() as i32).wrapping_add(d) as u32)
        }
        8..11 => {
            // Half an ulp of the rounded product, give or take one.
            let p = (x * y).abs().to_bits();
            let e = (p >> 23).saturating_sub(24);
            let d = rng.below(3) as u32;
            f((e << 23).wrapping_add(d).wrapping_sub(1) & 0x7FFF_FFFF | (rng.bool() as u32) << 31)
        }
        _ => draw(rng),
    };
    data(slot(rng, x), slot(rng, y), slot(rng, z))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let eps = f32::EPSILON;
        assert_eq!(reference(1.0 + eps, 1.0 - eps, -1.0), -eps * eps);
        assert_eq!(reference(f32::INFINITY, 0.0, 1.0).to_bits(), 0x7FC0_0000);
        assert_eq!(reference(-0.0, 1.0, -0.0).to_bits(), 0x8000_0000);
        assert_eq!(reference(-0.0, 1.0, 0.0).to_bits(), 0);
        assert_eq!(reference(3.0, 5.0, -15.0).to_bits(), 0);
        assert_eq!(reference(MIN_SUB, 0.5, 0.0).to_bits(), 0);
        assert_eq!(reference(MIN_SUB, 0.5 + eps, 0.0).to_bits(), 1);
    }
}
