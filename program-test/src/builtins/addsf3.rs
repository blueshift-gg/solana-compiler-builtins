//! `__addsf3`: f32 addition, round to nearest, ties to even.
//!
//! See [`super::addsf`] and [`crate::host::addsf`] for the payload, the
//! reference (the host's `a + b`) and the NaN contract.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __addsf3(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::addsf::run(mode, r, __addsf3)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    addsf::{self, add},
    f32class::{f, reg, CmpRow, MAX_SUB, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    addsf::scenarios("addsf3", add, &rows())
}

/// `a, b` from [`addsf::fuzz`]; the expected result is the host's `a + b`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    addsf::fuzz("addsf3", add, rng)
}

/// The high half of the `dirty_hi` registers.
#[cfg(not(target_arch = "bpf"))]
const HI: u32 = 0xDEAD_BEEF;

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<CmpRow<u32>> {
    let c = |x: f32| reg(x, 0);
    let d = |x: f32| reg(x, HI);
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    vec![
        ("normal", c(std::f32::consts::PI), c(std::f32::consts::E), 0x40BB_8418),
        ("normal_mixed_sign", c(1.5), c(-0.25), 0x3FA0_0000),
        ("normal_tie_even", c(f(0x3F80_0001)), c(f(0x3380_0000)), 0x3F80_0002),
        ("normal_tie_down", c(f(0x3F80_0000)), c(f(0x3380_0000)), 0x3F80_0000),
        ("carry", c(f(0x3FFF_FFFF)), c(f(0x3400_0000)), 0x4000_0000),
        ("cancel_to_zero", c(1.0), c(-1.0), 0),
        ("cancel_partial", c(f(0x3F80_0001)), c(-1.0), 0x3400_0000),
        ("borrow_binade", c(1.0), c(f(0xB380_0001)), 0x3F7F_FFFF),
        ("far_apart", c(1.0), c(f(0x3200_0000)), 0x3F80_0000),
        ("far_apart_sub", c(1.0), c(f(0xB200_0000)), 0x3F80_0000),
        ("subnormal_operand", c(MAX_SUB), c(MIN_SUB), 0x0080_0000),
        ("subnormal_result", c(f(0x00C0_0000)), c(-f32::MIN_POSITIVE), 0x0040_0000),
        ("subnormal_mixed", c(f32::MIN_POSITIVE), c(-MIN_SUB), 0x007F_FFFF),
        ("underflow_zero", c(MIN_SUB), c(-MIN_SUB), 0),
        ("overflow_inf", c(f32::MAX), c(f32::MAX), 0x7F80_0000),
        ("overflow_round", c(f32::MAX), c(f(0x7380_0000)), 0x7F80_0000),
        ("max_no_overflow", c(f32::MAX), c(f(0x72FF_FFFF)), 0x7F7F_FFFF),
        ("overflow_tie", c(f32::MAX), c(f(0x7300_0000)), 0x7F80_0000),
        ("nan_operand", c(QNAN), c(1.0), 0x7FC0_0000),
        ("nan_right", c(1.0), c(f(0xFFC0_0001)), 0x7FC0_0001),
        ("snan_operand", c(SNAN), c(1.0), 0x7FC0_0001),
        ("inf_operand", c(inf), c(1.0), 0x7F80_0000),
        ("inf_right", c(-1.0), c(ninf), 0xFF80_0000),
        ("inf_inf", c(inf), c(inf), 0x7F80_0000),
        ("inf_minus_inf", c(inf), c(ninf), 0x7FC0_0000),
        ("zero_operand", c(2.5), c(0.0), 0x4020_0000),
        ("zero_left", c(-0.0), c(-2.5), 0xC020_0000),
        ("zeros", c(0.0), c(-0.0), 0),
        // The longest path: a cancellation down to `2^37` (every step of the
        // normalization shifts), and a subnormal result.
        ("worst_cu", c(f(0x0100_0000)), c(f(0x80FF_FFFF)), 0x0000_0001),
        ("neg_zeros", c(-0.0), c(-0.0), 0x8000_0000),
        // The high halves are ignored, and the result is zero-extended, on
        // every path that returns an operand or a constant.
        ("dirty_hi_normal", d(-1.5), d(0.25), 0xBFA0_0000),
        ("dirty_hi_far_apart", d(-1.0), d(f(0x3200_0000)), 0xBF80_0000),
        ("dirty_hi_inf", d(ninf), d(1.0), 0xFF80_0000),
        ("dirty_hi_inf_right", d(1.0), d(ninf), 0xFF80_0000),
        ("dirty_hi_nan", d(f(0xFFC0_0001)), d(1.0), 0x7FC0_0001),
        ("dirty_hi_inf_minus_inf", d(inf), d(ninf), 0x7FC0_0000),
        ("dirty_hi_zero_left", d(0.0), d(-2.5), 0xC020_0000),
        ("dirty_hi_zero_right", d(-2.5), d(0.0), 0xC020_0000),
        ("dirty_hi_zeros", d(-0.0), d(-0.0), 0x8000_0000),
        ("dirty_hi_cancel", d(-1.0), d(1.0), 0),
        ("dirty_hi_subnormal_result", d(f(0x80C0_0000)), d(f32::MIN_POSITIVE), 0x8040_0000),
        ("dirty_hi_overflow", d(f32::MIN), d(f32::MIN), 0xFF80_0000),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        addsf::check::known_answers(add, &rows());
    }
}
