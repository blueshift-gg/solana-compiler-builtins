//! `__mulsf3`: f32 multiplication.
//!
//! Payload: `[a][b][expected]`, one slot each; `a` and `b` are the argument
//! registers (the f32 bits in the low half and whatever the caller left in
//! the high half, see [`crate::host::f32class`]), `expected` the host's own
//! `a * b` on the low halves, zero-extended: the builtin's whole `r0` is
//! compared with it (LLVM's callers take an f32 libcall result as
//! zero-extended). Where the host's product is NaN, any quiet NaN with a zero
//! high half matches (`MODE_NAN`). `run` calls the symbol through a
//! black-boxed function pointer over `u64` registers, so the high halves
//! reach the builtin as the payload has them.
//!
//! Half of the fuzz draws are products on or next to a rounding midpoint
//! ([`near_mul32`]), of normal and of subnormal results.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __mulsf3(a: u64, b: u64) -> u64;
}

/// The result register: compared exactly, or (`MODE_NAN`) a quiet f32 NaN in
/// the low half with a zero high half.
#[cfg(target_arch = "bpf")]
#[derive(PartialEq)]
struct Reg32(u64);

#[cfg(target_arch = "bpf")]
impl super::Checked for Reg32 {
    fn is_nan(&self) -> bool {
        self.0 >> 32 == 0 && self.0 & 0x7FFF_FFFF >= 0x7FC0_0000
    }
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u64(), r.u64(), r.u64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(u64, u64) -> u64 = core::hint::black_box(__mulsf3);
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| Reg32(unsafe { op(a, b) }),
        Reg32(expected),
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f32class::{clean, draw, f, low, reg, slot, CmpRow, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::{MODE_EXACT, MODE_NAN},
};

/// The reference: the host's f32 product.
#[cfg(not(target_arch = "bpf"))]
pub fn op(a: f32, b: f32) -> f32 {
    a * b
}

/// Instruction data for registers `a`, `b`: the expected result is the host's
/// product of their low halves, zero-extended; `MODE_NAN` (any quiet NaN,
/// zero-extended) when that is a NaN.
#[cfg(not(target_arch = "bpf"))]
fn data(a: u64, b: u64) -> Vec<u8> {
    let expected = op(low(a), low(b));
    let mode = if expected.is_nan() {
        MODE_NAN
    } else {
        MODE_EXACT
    };
    let payload: Vec<u8> = [a, b, expected.to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("mulsf3", mode, &payload)
}

/// The registers of the `dirty_hi` scenarios: the high halves set.
#[cfg(not(target_arch = "bpf"))]
const HI: u32 = 0xDEAD_BEEF;

/// The f32 NaN of `∞ · 0` (`f32::NAN`).
#[cfg(not(target_arch = "bpf"))]
const N: u32 = 0x7FC0_0000;

/// `(scenario name, a register, b register, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
pub fn rows() -> Vec<CmpRow<u32>> {
    let c = |a: u32, b: u32| clean(f(a), f(b));
    let r = |name, (a, b): (u64, u64), want| (name, a, b, want);
    vec![
        r("normal", c(0x3FC0_0000, 0x4000_0000), 0x4040_0000),
        r("normal_neg", c(0xBFC0_0000, 0x4000_0000), 0xC040_0000),
        r("normal_rounded", clean(core::f32::consts::PI, core::f32::consts::E), 0x4108_A2C0),
        // The product's top bit at `2^46` (shifted up by one) and at `2^47`.
        r("low_product", c(0x3F80_0001, 0x3F80_0001), 0x3F80_0002),
        r("high_product", c(0x3FFF_FFFF, 0x3FFF_FFFF), 0x407F_FFFE),
        // Exact half-ulp ties: to the even neighbour, up and down.
        r("tie_even_up", c(0x3F80_0001, 0x3FC0_0000), 0x3FC0_0002),
        r("tie_even_down", c(0x3F80_0003, 0x3FC0_0000), 0x3FC0_0004),
        r("tie_high_even_down", c(0x3FAA_AAAE, 0x3FC0_0000), 0x4000_0002),
        r("tie_high_even_up", c(0x3FAA_AAB2, 0x3FC0_0000), 0x4000_0006),
        // A carry into the next binade, and one into infinity.
        r("carry_binade", c(0x3FB5_0F52, 0x3FB4_FA95), 0x4000_0000),
        r("carry_inf", c(0x7EB5_0F52, 0x4034_FA95), 0x7F80_0000),
        r("max", c(0x7F7F_FFFF, 0x3F80_0000), 0x7F7F_FFFF),
        r("overflow_inf", c(0x7F7F_FFFF, 0x4000_0000), 0x7F80_0000),
        r("overflow_neg_inf", c(0xFF00_0000, 0x7F00_0000), 0xFF80_0000),
        r("overflow_far", c(0x7F7F_FFFF, 0x7F7F_FFFF), 0x7F80_0000),
        // Subnormal results, rounding to zero, to the smallest subnormal and to
        // `MIN_POSITIVE`.
        r("subnormal_result", c(0x0080_0000, 0x3F00_0000), 0x0040_0000),
        r("subnormal_result_neg", c(0x8100_0000, 0x3E80_0001), 0x8040_0000),
        r("subnormal_sticky", c(0x0080_0001, 0x3F00_0001), 0x0040_0001),
        r("subnormal_tie_even", c(0x0080_0003, 0x3F00_0000), 0x0040_0002),
        r("subnormal_carry_min_normal", c(0x007F_FFFF, 0x3F80_0001), 0x0080_0000),
        r("underflow_zero", c(0x0000_0001, 0x3F00_0000), 0),
        r("underflow_min_sub", c(0x0000_0001, 0x3F40_0000), 1),
        r("underflow_neg_zero", c(0x8080_0000, 0x0080_0000), 0x8000_0000),
        // `2^-126 · 2^-23` is exact (`p` shifted right by 23); `2^-150` a tie
        // (by 24); just below `2^-150` shifted by 25 is `±0` at once.
        r("underflow_shift_23", c(0x0080_0000, 0x3400_0000), 1),
        r("underflow_shift_24", c(0x0080_0000, 0x3380_0000), 0),
        r("underflow_shift_24_up", c(0x0080_0000, 0x3380_0001), 1),
        r("underflow_shift_25", c(0x0080_0000, 0x337F_FFFF), 0),
        // Subnormal operands: normalized, with a normal or a subnormal result.
        r("subnormal_operand", clean(MIN_SUB, f(0x7200_0000)), 0x2780_0000),
        r("subnormal_operand_b", clean(f(0x7200_0000), MIN_SUB), 0x2780_0000),
        r("subnormal_operand_max", clean(MAX_SUB, f(0x4B00_0000)), 0x0BFF_FFFE),
        r("subnormal_operand_sub_result", clean(MIN_SUB, f(0x3FC0_0000)), 2),
        r("both_subnormal", clean(MAX_SUB, f(0x8000_0001)), 0x8000_0000),
        // The costliest path (the proved bound, `mulsf3_not_cu88`): a normal operand times
        // the smallest subnormal second operand (four steps of the binary search), a
        // subnormal result whose shifted-out bits are zero (a tie, to even).
        r("worst_cu", c(0x3FC0_0000, 0x0000_0001), 2),
        // Zeros keep the product's sign.
        r("zero", c(0, 0x4000_0000), 0),
        r("zero_neg", c(0x8000_0000, 0x4000_0000), 0x8000_0000),
        r("zero_b", c(0xC000_0000, 0), 0x8000_0000),
        r("zero_subnormal", c(0x8000_0000, 0x8000_0001), 0),
        r("zero_zero", c(0x8000_0000, 0x8000_0000), 0),
        // Infinities.
        r("inf", c(0x7F80_0000, 0x4000_0000), 0x7F80_0000),
        r("inf_neg", c(0x7F80_0000, 0xC000_0000), 0xFF80_0000),
        r("inf_b", c(0x8000_0001, 0xFF80_0000), 0x7F80_0000),
        r("inf_inf", c(0xFF80_0000, 0x7F80_0000), 0xFF80_0000),
        r("inf_zero", c(0x7F80_0000, 0x8000_0000), N),
        r("zero_inf", c(0, 0xFF80_0000), N),
        // NaN operands: any quiet NaN.
        r("nan", clean(QNAN, 2.0), N),
        r("nan_b", clean(2.0, f(0xFFC0_1234)), N),
        r("snan", clean(SNAN, 2.0), N),
        r("snan_b", clean(-0.0, SNAN), N),
        r("nan_inf", clean(f32::INFINITY, SNAN), N),
        r("nan_nan", clean(SNAN, QNAN), N),
        // The high halves are ignored, and the result is zero-extended, on
        // every path that returns an operand's bits or computes from them.
        ("dirty_hi_normal", reg(-1.5, HI), reg(2.0, !HI), 0xC040_0000),
        ("dirty_hi_nan", reg(SNAN, HI), reg(2.0, HI), N),
        ("dirty_hi_nan_b", reg(2.0, HI), reg(f(0xFF80_0001), !HI), N),
        ("dirty_hi_inf", reg(f32::INFINITY, HI), reg(-2.0, HI), 0xFF80_0000),
        ("dirty_hi_inf_zero", reg(0.0, HI), reg(f32::NEG_INFINITY, !HI), N),
        ("dirty_hi_zero", reg(-0.0, !HI), reg(3.0, HI), 0x8000_0000),
        ("dirty_hi_subnormal", reg(MIN_SUB, HI), reg(f(0x7200_0000), !HI), 0x2780_0000),
        ("dirty_hi_overflow", reg(f32::MAX, HI), reg(-2.0, HI), 0xFF80_0000),
        ("dirty_hi_underflow", reg(MIN_SUB, !HI), reg(-0.75, HI), 0x8000_0001),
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

/// `a, b` on or next to a rounding midpoint half of the time, from the
/// `f32class` draw otherwise, in registers with random high halves one time
/// in two; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (a, b) = if rng.bool() {
        near_mul32(rng)
    } else {
        (draw(rng), draw(rng))
    };
    data(slot(rng, a), slot(rng, b))
}

/// The inverse of an odd `x` modulo `2^64` (Newton's iteration).
#[cfg(not(target_arch = "bpf"))]
fn inverse(x: u64) -> u64 {
    let mut y = x;
    for _ in 0..6 {
        y = y.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(y)));
    }
    y
}

/// f32 operands whose exact product is on or next to the midpoint between
/// two adjacent results. Normal results (`k = 23` or `24` dropped bits of the
/// 48-bit significand product): `y`'s low bits solved from `x · y ≡ 2^(k-1)
/// + t (mod 2^k)`, `t` 0 (an exact tie) or a small offset, the exponents
/// random in range. Subnormal results: a power of two times a significand
/// whose dropped bits are a midpoint, ± a small offset, scaled so that the
/// result drops `1..=24` of its bits.
#[cfg(not(target_arch = "bpf"))]
pub fn near_mul32(rng: &mut Rng) -> (f32, f32) {
    let off = |rng: &mut Rng| -> i64 {
        match rng.below(4) {
            0 => 0,
            1 => 1,
            2 => -1,
            _ => rng.below(64) as i64 - 32,
        }
    };
    let sign = |rng: &mut Rng, bits: u32| if rng.bool() { bits | 1 << 31 } else { bits };
    if rng.bool() {
        loop {
            let x = 1 << 23 | rng.next_u64() & 0x7F_FFFE | 1;
            let k = 23 + rng.below(2) as u32;
            let target = ((1i64 << (k - 1)) + off(rng)) as u64 & ((1 << k) - 1);
            let y = target.wrapping_mul(inverse(x)) & ((1 << k) - 1) | 1 << 23;
            if y >= 1 << 24 {
                continue;
            }
            let p = x * y;
            if (p >= 1 << 47) != (k == 24) {
                continue;
            }
            // The result's biased exponent is `ea + eb - 127 + (k == 24)`.
            let ea = 1 + rng.below(254);
            let lo = 128u64.saturating_sub(ea).max(1);
            let hi = (379u64 - ea).min(254);
            if lo > hi {
                continue;
            }
            let eb = lo + rng.below(hi - lo + 1);
            let a = (ea << 23 | (x & 0x7F_FFFF)) as u32;
            let b = (eb << 23 | (y & 0x7F_FFFF)) as u32;
            return (f(sign(rng, a)), f(sign(rng, b)));
        }
    }
    // `2^j · m` with `m`'s low `d` bits a midpoint: the result is the
    // subnormal `m >> d` rounded.
    let d = 1 + rng.below(24) as u32;
    let m = (1 << 23 | rng.next_u64() & 0x7F_FFFF) >> d << d;
    let half = 1i64 << (d - 1);
    let m = (m as i64 + half + off(rng).clamp(1 - half, half - 1)) as u64 & 0xFF_FFFF | 1 << 23;
    // `b = m · 2^(eb - 150)`, `a = 2^(ea - 127)`: the product is
    // `m · 2^(ea + eb - 277)`, `d` bits below `2^-149` when `ea + eb = 128 - d`.
    let s = 128 - d as u64;
    let ea = 1 + rng.below(s - 1);
    let eb = s - ea;
    let a = (ea << 23) as u32;
    let b = (eb << 23 | (m & 0x7F_FFFF)) as u32;
    if rng.bool() {
        (f(sign(rng, a)), f(sign(rng, b)))
    } else {
        (f(sign(rng, b)), f(sign(rng, a)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, b, known) in &rows {
            let got = op(low(a), low(b));
            assert!(
                got.to_bits() == known || (got.is_nan() && f(known).is_nan()),
                "{name}: host {:#x}, known {known:#x}",
                got.to_bits()
            );
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    /// The `near_mul32` draws are finite products, many of them exact
    /// half-ulp ties (`t = 0`).
    #[test]
    fn near_mul32_hits_ties() {
        let mut rng = Rng::new(7);
        let mut ties = 0;
        for _ in 0..10_000 {
            let (a, b) = near_mul32(&mut rng);
            let exact = a as f64 * b as f64;
            let r = a * b;
            assert!(r.is_finite(), "{a:e} {b:e}");
            let other = if (r as f64).abs() < exact.abs() {
                f(r.to_bits() + 1)
            } else {
                f(r.to_bits().wrapping_sub(1))
            };
            if (r as f64 - exact).abs() == (other as f64 - exact).abs() {
                ties += 1;
            }
        }
        assert!(ties > 1000, "{ties} ties");
    }
}
