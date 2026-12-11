//! `__subsf3`: f32 subtraction, round to nearest, ties to even.
//!
//! See [`super::addsf`] and [`crate::host::addsf`] for the payload, the
//! reference (the host's `a - b`) and the NaN contract. `__subsf3` calls
//! `__addsf3` with the sign of `b` flipped.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __subsf3(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::addsf::run(mode, r, __subsf3)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    addsf::{self, sub},
    f32class::{f, reg, CmpRow, MAX_SUB, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    addsf::scenarios("subsf3", sub, &rows())
}

/// `a, b` from [`addsf::fuzz`]; the expected result is the host's `a - b`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    addsf::fuzz("subsf3", sub, rng)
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
        ("normal", c(std::f32::consts::PI), c(std::f32::consts::E), 0x3ED8_BC38),
        ("normal_mixed_sign", c(1.5), c(-0.25), 0x3FE0_0000),
        ("normal_tie_even", c(f(0x3F80_0001)), c(f(0xB380_0000)), 0x3F80_0002),
        ("cancel_to_zero", c(1.0), c(1.0), 0),
        ("neg_cancel_to_zero", c(-1.0), c(-1.0), 0),
        ("borrow_binade", c(1.0), c(f(0x3380_0001)), 0x3F7F_FFFF),
        ("subnormal_operand", c(MIN_SUB), c(-MAX_SUB), 0x0080_0000),
        ("subnormal_result", c(f32::MIN_POSITIVE), c(MIN_SUB), 0x007F_FFFF),
        ("underflow_zero", c(MIN_SUB), c(MIN_SUB), 0),
        ("overflow_inf", c(f32::MAX), c(-f32::MAX), 0x7F80_0000),
        ("nan_operand", c(QNAN), c(1.0), 0x7FC0_0000),
        ("snan_operand", c(1.0), c(SNAN), 0x7FC0_0001),
        ("inf_operand", c(f32::MAX), c(ninf), 0x7F80_0000),
        ("inf_inf", c(inf), c(inf), 0x7FC0_0000),
        ("neg_inf_inf", c(ninf), c(inf), 0xFF80_0000),
        ("zero_operand", c(2.5), c(0.0), 0x4020_0000),
        ("zero_left", c(0.0), c(2.5), 0xC020_0000),
        ("zeros", c(-0.0), c(0.0), 0x8000_0000),
        ("zeros_pos", c(0.0), c(-0.0), 0),
        ("zeros_same", c(0.0), c(0.0), 0),
        // The longest path: `__addsf3`'s worst case with `b` negated (a
        // cancellation down to `2^37` and a subnormal result).
        ("worst_cu", c(f(0x0100_0000)), c(f(0x00FF_FFFF)), 0x0000_0001),
        // The high halves are ignored, and the result is zero-extended.
        ("dirty_hi_normal", d(-1.5), d(-0.25), 0xBFA0_0000),
        ("dirty_hi_inf_right", d(1.0), d(inf), 0xFF80_0000),
        ("dirty_hi_zero_left", d(0.0), d(2.5), 0xC020_0000),
        ("dirty_hi_zeros", d(-0.0), d(0.0), 0x8000_0000),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        addsf::check::known_answers(sub, &rows());
    }
}
