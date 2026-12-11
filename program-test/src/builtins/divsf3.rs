//! `__divsf3`: f32 division.
//!
//! Payload: `[a][b][expected: u64]`, one slot each; `a` and `b` are the
//! argument registers (the f32 bits in the low half, see
//! [`crate::host::f32class`]), `expected` the host's `a / b` of the low
//! halves, zero-extended, with every NaN as `f32::NAN` (`0x7FC0_0000`): the
//! builtin returns that one NaN, so the whole of `r0` is compared exactly.
//! `run` calls the `__divsf3` symbol directly through a black-boxed function
//! pointer that takes and returns the registers as `u64`, so the high halves
//! reach the builtin as the payload has them, and a dirty high half of the
//! result would show.
//!
//! A quotient of two normal numbers is never an exact tie, nor does it round
//! across a power of two (as for `divdf3`); ties exist among subnormal
//! results only (`sub_tie_*`). Half of the fuzz draws are quotients just
//! above or below a normal rounding midpoint ([`near_div`]), a quarter on or
//! near a subnormal one ([`near_div_subnormal`]), the rest from the `f32`
//! class draw.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __divsf3(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u64(), r.u64(), r.u64()) else {
        return false;
    };
    let div: unsafe extern "C" fn(u64, u64) -> u64 = core::hint::black_box(__divsf3);
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| unsafe { div(a, b) },
        expected,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f32class::{self, f, low, reg, slot, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// The expected register: the host's quotient, a NaN as `f32::NAN`.
#[cfg(not(target_arch = "bpf"))]
pub fn expected(a: f32, b: f32) -> u64 {
    let q = a / b;
    if q.is_nan() {
        0x7FC0_0000
    } else {
        q.to_bits() as u64
    }
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64, b: u64) -> Vec<u8> {
    let payload: Vec<u8> = [a, b, expected(low(a), low(b))]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("divsf3", MODE_EXACT, &payload)
}

/// `(scenario name, a register, b register, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
type Row = (&'static str, u64, u64, u32);

#[cfg(not(target_arch = "bpf"))]
const HI: u32 = 0xDEAD_BEEF;

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    let c = |a: f32, b: f32| (reg(a, 0), reg(b, 0));
    let row = |name, (a, b): (u64, u64), known| (name, a, b, known);
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    vec![
        row("normal", c(core::f32::consts::PI, core::f32::consts::E), 0x3F93_EEE0),
        row("seven_halves", c(7.0, 2.0), 0x4060_0000),
        row("neg", c(-9.0, 4.0), 0xC010_0000),
        row("third", c(1.0, 3.0), 0x3EAA_AAAB),
        row("neg_neg", c(-1.0, -3.0), 0x3EAA_AAAB),
        row("max_max", c(f32::MAX, f32::MAX), 0x3F80_0000),
        // n ≥ d: no doubling of the dividend's significand.
        row("ratio_above_one", c(1.5, 1.25), 0x3F99_999A),
        // 1 / (1 + 2^-23): the quotient's significand is all ones.
        row("below_one", c(1.0, f(0x3F80_0001)), 0x3F7F_FFFE),
        // (1 - 2^-24) / (1 - 2^-23)... the closest quotient below 1.
        row("just_below_binade", c(f(0x3F7F_FFFE), f(0x3F7F_FFFF)), 0x3F7F_FFFF),
        row("max_quotient_significand", c(f(0x3FFF_FFFF), 1.0), 0x3FFF_FFFF),
        row("exact_power_of_two", c(core::f32::consts::PI * 8.0, core::f32::consts::PI), 0x4100_0000),
        // Overflow, and the largest finite quotients.
        row("overflow_inf", c(f32::MAX, 0.5), 0x7F80_0000),
        row("neg_overflow_inf", c(f32::MAX, -0.5), 0xFF80_0000),
        row("max_finite_quotient", c(f(0x7F7F_FFFE), f(0x3F7F_FFFF)), 0x7F7F_FFFF),
        row("max_div_min_sub", c(f32::MAX, MIN_SUB), 0x7F80_0000),
        // Subnormal results, ties, a carry to `MIN_POSITIVE`, underflow.
        row("subnormal_result", c(f32::MIN_POSITIVE, 2.0), 0x0040_0000),
        row("max_subnormal_result", c(f32::MIN_POSITIVE, f(0x3F80_0001)), 0x007F_FFFF),
        row("round_up_to_min_positive", c(f(0x00FF_FFFF), 2.0), 0x0080_0000),
        row("sub_tie_even", c(f(3), 2.0), 2),
        row("sub_tie_down", c(f(5), 2.0), 2),
        row("sub_tie_from_normal", c(f(0x0080_0003), 4.0), 0x0020_0001),
        row("sub_sticky", c(f32::MIN_POSITIVE, 3.0), 0x002A_AAAB),
        row("underflow_zero", c(MIN_SUB, 2.0), 0),
        row("underflow_above_half", c(MIN_SUB, f(0x3FFF_FFFF)), 1),
        row("neg_underflow_zero", c(-MIN_SUB, 2.0), 0x8000_0000),
        row("underflow_far", c(MIN_SUB, f32::MAX), 0),
        row("min_normal_div_max", c(f32::MIN_POSITIVE, f32::MAX), 0),
        // Subnormal operands.
        row("subnormal_operand", c(MIN_SUB, MIN_SUB), 0x3F80_0000),
        row("subnormal_dividend", c(MAX_SUB, 0.5), 0x00FF_FFFE),
        row("subnormal_divisor", c(1.0, MIN_SUB), 0x7F80_0000),
        row("subnormal_divisor_finite", c(f(0x0800_0000), MAX_SUB), 0x4700_0001),
        row("subnormal_both", c(f(0x0000_0123), f(0x0045_6789)), 0x3886_2B8C),
        // The costliest input (lean/Builtins/Float/Divsf3/Worst.lean): a subnormal
        // dividend normalized by every step from its 8-bit start, a normal divisor
        // with the larger significand, and an exact subnormal quotient (160 · 2^-149).
        row("worst_cu", c(f(0x104), f(0x3850_0000)), 0x0050_0000),
        // Specials.
        row("inf_operand", c(inf, 2.0), 0x7F80_0000),
        row("neg_inf_operand", c(ninf, -2.0), 0x7F80_0000),
        row("inf_div_zero", c(inf, -0.0), 0xFF80_0000),
        row("inf_div_sub", c(ninf, MIN_SUB), 0xFF80_0000),
        row("div_inf", c(2.0, inf), 0),
        row("neg_div_inf", c(-2.0, inf), 0x8000_0000),
        row("zero_div_inf", c(-0.0, ninf), 0),
        row("zero_operand", c(1.0, 0.0), 0x7F80_0000),
        row("div_neg_zero", c(1.0, -0.0), 0xFF80_0000),
        row("sub_div_zero", c(-MIN_SUB, 0.0), 0xFF80_0000),
        row("zero_dividend", c(-0.0, -3.0), 0),
        row("zero_div_sub", c(0.0, -MIN_SUB), 0x8000_0000),
        row("zero_div_zero", c(0.0, -0.0), 0x7FC0_0000),
        row("inf_div_inf", c(inf, ninf), 0x7FC0_0000),
        row("nan_operand", c(QNAN, 1.0), 0x7FC0_0000),
        row("nan_divisor", c(1.0, -QNAN), 0x7FC0_0000),
        row("snan_operand", c(SNAN, 2.0), 0x7FC0_0000),
        row("snan_divisor", c(0.0, SNAN), 0x7FC0_0000),
        row("nan_payload", c(f(0xFFC1_2345), inf), 0x7FC0_0000),
        // The high halves are ignored, and the result's is zero.
        ("dirty_hi_normal", reg(-9.0, HI), reg(4.0, !HI), 0xC010_0000),
        ("dirty_hi_nan", reg(QNAN, HI), reg(1.0, HI), 0x7FC0_0000),
        ("dirty_hi_inf", reg(inf, HI), reg(-2.0, HI), 0xFF80_0000),
        ("dirty_hi_zero", reg(-0.0, HI), reg(3.0, HI), 0x8000_0000),
        ("dirty_hi_div_zero", reg(1.0, HI), reg(0.0, HI), 0x7F80_0000),
        ("dirty_hi_subnormal", reg(MIN_SUB, HI), reg(f(0x0000_0003), !HI), 0x3EAA_AAAB),
        ("dirty_hi_underflow", reg(f32::MIN_POSITIVE, u32::MAX), reg(3.0, u32::MAX), 0x002A_AAAB),
        ("dirty_hi_overflow", reg(f32::MAX, u32::MAX), reg(-0.5, u32::MAX), 0xFF80_0000),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a, b, _)| Scenario {
            name,
            data: data(a, b),
        })
        .collect()
}

/// `b⁻¹ mod 2^32` for an odd `b`.
#[cfg(not(target_arch = "bpf"))]
fn inverse_mod_2_32(x: u32) -> u32 {
    let mut y = x;
    for _ in 0..4 {
        y = y.wrapping_mul(2u32.wrapping_sub(x.wrapping_mul(y)));
    }
    y
}

/// `s · 2^e` as an f32 (exact for `s < 2^24` while normal), randomly signed.
#[cfg(not(target_arch = "bpf"))]
fn scaled(rng: &mut Rng, s: u32, e: i32) -> f32 {
    let x = (s as f64 * 2f64.powi(e)) as f32;
    if rng.bool() {
        -x
    } else {
        x
    }
}

/// Operands whose quotient lies just above or below a normal rounding
/// midpoint: `a · 2^25 = m · b − t` with `m` an odd 25-bit integer (a
/// midpoint between two 24-bit significands), `2^20 ≤ b < 2^24` and
/// `0 < |t| < 2^16`, so at most `1/32` of an ulp off the midpoint,
/// found by solving `m · b ≡ t (mod 2^25)` for `b`; then scaled so that the
/// quotient is normal (or, rarely, near overflow or underflow).
#[cfg(not(target_arch = "bpf"))]
pub fn near_div(rng: &mut Rng) -> (f32, f32) {
    const MASK25: u32 = (1 << 25) - 1;
    loop {
        let m = 1 << 24 | rng.next_u64() as u32 & ((1 << 24) - 1) | 1;
        let k = 1 + rng.below(16) as u32;
        let t = 1 + (rng.next_u64() as u32) % ((1 << k) - 1).max(1);
        let t = if rng.bool() { t.wrapping_neg() } else { t };
        let b = t.wrapping_mul(inverse_mod_2_32(m)) & MASK25;
        if !(1 << 20..1 << 24).contains(&b) {
            continue;
        }
        let num = (m as u64 * b as u64).wrapping_sub(t as i32 as i64 as u64);
        debug_assert!(num & u64::from(MASK25) == 0);
        let a = num >> 25;
        if a == 0 || a >= 1 << 24 {
            continue;
        }
        let ea = rng.below(161) as i32 - 80 - 23;
        let eb = rng.below(161) as i32 - 80 - 23;
        return (scaled(rng, a as u32, ea), scaled(rng, b, eb));
    }
}

/// Operands whose quotient is on or near a subnormal rounding midpoint
/// `(u + 1/2) · 2^-149`: an exact tie when `b` is a power of two, within
/// about half a unit otherwise; `u` uniform, small, or `2^23 - 1` (the tie
/// below `MIN_POSITIVE`, which rounds up to it).
#[cfg(not(target_arch = "bpf"))]
pub fn near_div_subnormal(rng: &mut Rng) -> (f32, f32) {
    let u = match rng.below(4) {
        0 => (1 << 23) - 1,
        1 => rng.below(1 << 8),
        _ => rng.next_u64() & ((1 << 23) - 1),
    };
    let m = if rng.bool() {
        1 << 23
    } else {
        1 << 23 | rng.next_u64() as u32 & ((1 << 23) - 1)
    };
    let j = 1 + rng.below(100) as u32;
    let b = f((127 + j) << 23 | m & ((1 << 23) - 1));
    let b = if rng.bool() { -b } else { b };
    // `(2u + 1) · 2^-150 · b`, rounded once to f32.
    let a = ((2 * u + 1) as f64 * 2f64.powi(-150) * b as f64) as f32;
    (if rng.bool() { -a } else { a }, b)
}

/// Half near a normal midpoint, a quarter near a subnormal one, a quarter
/// from the `f32` class draw; random high halves one time in two.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (a, b) = match rng.below(4) {
        0 | 1 => near_div(rng),
        2 => near_div_subnormal(rng),
        _ => (f32class::draw(rng), f32class::draw(rng)),
    };
    let (ra, rb) = (slot(rng, a), slot(rng, b));
    data(ra, rb)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, b, known) in &rows {
            assert_eq!(expected(low(a), low(b)), known as u64, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    /// `near_div` quotients are within a small fraction of an ulp of a
    /// midpoint, and `near_div_subnormal` ones round to at most
    /// `MIN_POSITIVE`.
    #[test]
    fn near_midpoints() {
        let mut rng = Rng::new(1);
        for _ in 0..10_000 {
            let (a, b) = near_div(&mut rng);
            let q = a as f64 / b as f64;
            let r = (a / b) as f64;
            if (a / b).is_normal() {
                let ulp = f32::from_bits((a / b).abs().to_bits() + 1) as f64 - r.abs();
                let off = ((q - r).abs() / ulp - 0.5).abs();
                assert!(off < 0.05, "{a:e} / {b:e}: {off}");
            }
            let (a, b) = near_div_subnormal(&mut rng);
            assert!((a / b).abs() <= f32::MIN_POSITIVE, "{a:e} / {b:e}");
        }
    }
}
