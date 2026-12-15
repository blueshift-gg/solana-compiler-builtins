//! `fdimf`: f32 positive difference (`abs_sub`, C's `fdimf`).
//!
//! See [`super::addsf`] and [`crate::host::addsf`] for the payload and the
//! NaN contract (the f32 bits in the low halves of the argument registers,
//! the result zero-extended). The expected result is [`fdimf_ref`]: the
//! host's `a - b` if `a > b`, `+0` if `a <= b`, NaN if either operand is
//! NaN. `fdimf` calls `__addsf3` with the sign of `b` flipped.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fdimf(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::addsf::run(mode, r, fdimf)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    addsf,
    f32class::{f, reg, CmpRow, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

/// C's `fdimf` on the host: `a - b` if `a > b`, `+0` if `a <= b`, NaN if
/// either operand is NaN.
#[cfg(not(target_arch = "bpf"))]
pub fn fdimf_ref(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() {
        f32::NAN
    } else if a > b {
        a - b
    } else {
        0.0
    }
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    addsf::scenarios("fdimf", fdimf_ref, &rows())
}

/// `a, b` from [`addsf::fuzz`]; the expected result is [`fdimf_ref`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    addsf::fuzz("fdimf", fdimf_ref, rng)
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
        ("gt", c(3.5), c(2.0), 0x3FC0_0000),
        ("lt", c(2.0), c(3.5), 0),
        ("eq", c(1.5), c(1.5), 0),
        ("both_neg", c(-1.0), c(-2.0), 0x3F80_0000),
        ("both_neg_rev", c(-2.0), c(-1.0), 0),
        ("mixed_sign", c(1.0), c(-1.0), 0x4000_0000),
        ("mixed_sign_rev", c(-1.0), c(1.0), 0),
        ("zeros", c(0.0), c(-0.0), 0),
        ("zeros_rev", c(-0.0), c(0.0), 0),
        ("neg_zeros", c(-0.0), c(-0.0), 0),
        ("min_sub", c(MIN_SUB), c(0.0), 1),
        ("rounded", c(1.0), c(f(0x3300_0001)), 0x3F7F_FFFF),
        ("overflow_inf", c(f32::MAX), c(f32::MIN), 0x7F80_0000),
        ("inf", c(inf), c(ninf), 0x7F80_0000),
        ("inf_inf", c(inf), c(inf), 0),
        ("ninf_lt", c(ninf), c(1.0), 0),
        ("nan", c(QNAN), c(1.0), 0x7FC0_0000),
        ("nan_right", c(-1.0), c(QNAN), 0x7FC0_0000),
        ("snan", c(SNAN), c(ninf), 0x7FC0_0000),
        ("neg_nan_right", c(inf), c(-QNAN), 0x7FC0_0000),
        // `__addsf3`'s worst case (a cancellation down to `2^37` and a
        // subnormal result) after the comparisons, on the path where `a` is
        // nonnegative and on the one where both are negative.
        ("worst_cu", c(f(0x0100_0000)), c(f(0x00FF_FFFF)), 1),
        ("worst_cu_neg", c(f(0x80FF_FFFF)), c(f(0x8100_0000)), 1),
        // The high halves are ignored, and the result is zero-extended: on
        // the NaN, `+0` and subtraction paths.
        ("dirty_hi_gt", d(-0.25), d(-1.5), 0x3FA0_0000),
        ("dirty_hi_le", d(-1.5), d(-0.25), 0),
        ("dirty_hi_zeros", d(0.0), d(-0.0), 0),
        ("dirty_hi_nan", d(1.0), d(SNAN), 0x7FC0_0000),
        ("dirty_hi_inf", d(inf), d(1.0), 0x7F80_0000),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        addsf::check::known_answers(fdimf_ref, &rows());
    }
}
