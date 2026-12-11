//! `f32` operand classes and the shared host-side scenario/fuzz plumbing of
//! the f32 builtins (`gesf2` … `unordsf2`, `extendsfdf2`, `truncdfsf2`).
//!
//! An `f32` argument travels in a 64-bit register, and its payload slot is
//! that whole register: the f32 bits in the low half and whatever the caller
//! left in the high half. LLVM's callers zero-extend (the high half is 0), but
//! the builtins ignore it, so the fuzz draws put random bits there one time in
//! two ([`slot`]) and the `dirty_hi` scenarios pin a few.

use super::{encode, rng::Rng, Scenario};
use crate::wire::MODE_EXACT;

/// The `f32` with these bits (for scenario tables).
pub const fn f(bits: u32) -> f32 {
    f32::from_bits(bits)
}

pub const QNAN: f32 = f(0x7FC0_0000);
pub const SNAN: f32 = f(0x7F80_0001);
pub const MIN_SUB: f32 = f(1);
pub const MAX_SUB: f32 = f(0x007F_FFFF);

const SIGN: u32 = 1 << 31;
const MANT: u32 = (1 << 23) - 1;

/// Signed with probability 1/2.
fn signed(rng: &mut Rng, bits: u32) -> f32 {
    f32::from_bits(if rng.bool() { bits | SIGN } else { bits })
}

/// A named generator of one class of `f32`.
pub type Class = (&'static str, fn(&mut Rng) -> f32);

pub const CLASSES: &[Class] = &[
    ("pos_zero", |_| 0.0),
    ("neg_zero", |_| -0.0),
    ("min_subnormal", |rng| signed(rng, 1)),
    ("subnormal", |rng| {
        let bits = 1 + rng.next_u64() as u32 % MANT;
        signed(rng, bits)
    }),
    ("max_subnormal", |rng| signed(rng, MANT)),
    ("min_normal", |rng| signed(rng, 1 << 23)),
    ("one", |rng| signed(rng, 0x3F80_0000)),
    ("normal", |rng| {
        let exp = 127 - 32 + rng.below(65) as u32;
        let bits = exp << 23 | rng.next_u64() as u32 & MANT;
        signed(rng, bits)
    }),
    ("max_normal", |rng| signed(rng, 0x7F7F_FFFF)),
    ("inf", |_| f32::INFINITY),
    ("neg_inf", |_| f32::NEG_INFINITY),
    ("qnan", |rng| {
        let bits = 0x7FC0_0000 | rng.next_u64() as u32 & (MANT >> 1);
        signed(rng, bits)
    }),
    ("snan", |_| SNAN),
];

/// One draw: the class index and its value, or `None` and raw random bits.
pub fn draw_class(rng: &mut Rng) -> (Option<usize>, f32) {
    if rng.bool() {
        let i = rng.below(CLASSES.len() as u64) as usize;
        (Some(i), (CLASSES[i].1)(rng))
    } else {
        (None, f32::from_bits(rng.next_u64() as u32))
    }
}

/// A class value half of the time, raw random bits otherwise.
pub fn draw(rng: &mut Rng) -> f32 {
    draw_class(rng).1
}

/// The argument register of `x` as a caller leaves it: the bits zero-extended
/// (`clean`), or with `hi` in the high half.
pub fn reg(x: f32, hi: u32) -> u64 {
    (hi as u64) << 32 | x.to_bits() as u64
}

/// The register of `x`, with random high bits one time in two.
pub fn slot(rng: &mut Rng, x: f32) -> u64 {
    let hi = if rng.bool() { rng.next_u64() as u32 } else { 0 };
    reg(x, hi)
}

/// The `f32` in the low half of a register.
pub fn low(r: u64) -> f32 {
    f32::from_bits(r as u32)
}

/// An integer below `2^bits` (`bits ≤ 64`) near f32's rounding points: the
/// leading bit at a random place, 23 random significand bits below it, and
/// the bits below those a midpoint, one off it, zero, random or a single bit
/// (the integer-to-f32 conversions). One time in eight, any integer below
/// `2^25` (exact or with one dropped bit).
pub fn draw_round_u64(rng: &mut Rng, bits: u32) -> u64 {
    if rng.below(8) == 0 {
        return rng.next_u64() & ((1 << 25) - 1);
    }
    let lead = 24 + rng.below(u64::from(bits - 24)) as u32;
    let drop = lead - 23;
    let sig = (1 << 23) | (rng.next_u64() & ((1 << 23) - 1));
    let half = 1u64 << (drop - 1);
    let low = match rng.below(6) {
        0 => half,
        1 => half + 1,
        2 => half - 1,
        3 => 0,
        4 => rng.next_u64() & ((half << 1) - 1),
        _ => 1 << rng.below(u64::from(drop)),
    };
    sig << drop | low
}

/// Comparison scenarios: `(scenario name, a register, b register, known
/// answer)`, the answer a predicate (`bool`) or an exact result (`i64`).
pub type CmpRow<T> = (&'static str, u64, u64, T);

/// `(a, b)` as clean registers.
pub fn clean(a: f32, b: f32) -> (u64, u64) {
    (reg(a, 0), reg(b, 0))
}

/// Instruction data `[a][b][expected]`, one slot each.
pub fn cmp_data(name: &str, a: u64, b: u64, expected: u64) -> Vec<u8> {
    let payload: Vec<u8> = [a, b, expected]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode(name, MODE_EXACT, &payload)
}

/// One scenario per row, the expected answer being the host's `op` of the
/// low halves (`as u64`: a predicate as 0 or 1, an `i64` as its bits).
pub fn cmp_scenarios<T: Copy + Into<i64>>(
    name: &str,
    op: fn(f32, f32) -> T,
    rows: &[CmpRow<T>],
) -> Vec<Scenario> {
    rows.iter()
        .map(|&(scenario, a, b, _)| Scenario {
            name: scenario,
            data: cmp_data(name, a, b, op(low(a), low(b)).into() as u64),
        })
        .collect()
}

/// `a, b` from the `f32` draw (one time in eight `b = a`) in registers with
/// random high halves one time in two; the expected answer is the host's.
pub fn cmp_fuzz<T: Into<i64>>(name: &str, op: fn(f32, f32) -> T, rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    let b = if rng.below(8) == 0 { a } else { draw(rng) };
    let (ra, rb) = (slot(rng, a), slot(rng, b));
    cmp_data(name, ra, rb, op(a, b).into() as u64)
}

/// The exact result of `__lesf2`, `__ltsf2`, `__eqsf2` and `__nesf2`
/// (compiler-builtins' `to_default_cmp_result`): `-1`, `0`, `1` for `a < b`,
/// `a == b` (`+0 == -0`), `a > b`, and `1` if either is NaN.
pub fn le_result(a: f32, b: f32) -> i64 {
    match a.partial_cmp(&b) {
        Some(core::cmp::Ordering::Less) => -1,
        Some(core::cmp::Ordering::Equal) => 0,
        Some(core::cmp::Ordering::Greater) | None => 1,
    }
}

/// The exact result of `__unordsf2`: `1` if either operand is NaN, else `0`.
pub fn unord_result(a: f32, b: f32) -> i64 {
    i64::from(a.is_nan() || b.is_nan())
}

/// The registers of the `dirty_hi` scenarios: the high halves set.
const HI: u32 = 0xDEAD_BEEF;

/// The scenarios of `__lesf2`, `__ltsf2`, `__eqsf2` and `__nesf2` (one body,
/// so one table), with their known results.
#[rustfmt::skip]
pub fn le_rows() -> Vec<CmpRow<i64>> {
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    let c = clean;
    vec![
        ("gt", c(2.0, 1.0).0, c(2.0, 1.0).1, 1),
        ("eq", c(1.0, 1.0).0, c(1.0, 1.0).1, 0),
        ("lt", c(1.0, 2.0).0, c(1.0, 2.0).1, -1),
        ("both_neg", c(-1.0, -2.0).0, c(-1.0, -2.0).1, 1),
        ("both_neg_lt", c(-2.0, -1.0).0, c(-2.0, -1.0).1, -1),
        ("both_neg_eq", c(-1.0, -1.0).0, c(-1.0, -1.0).1, 0),
        ("signed_zeros", c(0.0, -0.0).0, c(0.0, -0.0).1, 0),
        ("signed_zeros_rev", c(-0.0, 0.0).0, c(-0.0, 0.0).1, 0),
        ("mixed_sign", c(1.0, -1.0).0, c(1.0, -1.0).1, 1),
        ("mixed_sign_rev", c(-1.0, 1.0).0, c(-1.0, 1.0).1, -1),
        ("inf", c(inf, f32::MAX).0, c(inf, f32::MAX).1, 1),
        ("max_ninf", c(f32::MAX, ninf).0, c(f32::MAX, ninf).1, 1),
        ("inf_inf", c(inf, inf).0, c(inf, inf).1, 0),
        ("ninf_ninf", c(ninf, ninf).0, c(ninf, ninf).1, 0),
        ("ninf_inf", c(ninf, inf).0, c(ninf, inf).1, -1),
        ("min_sub", c(MIN_SUB, 0.0).0, c(MIN_SUB, 0.0).1, 1),
        ("neg_min_sub", c(-MIN_SUB, 0.0).0, c(-MIN_SUB, 0.0).1, -1),
        ("nan", c(QNAN, 1.0).0, c(QNAN, 1.0).1, 1),
        ("nan_right", c(1.0, QNAN).0, c(1.0, QNAN).1, 1),
        ("nan_both", c(QNAN, QNAN).0, c(QNAN, QNAN).1, 1),
        ("snan", c(SNAN, 1.0).0, c(SNAN, 1.0).1, 1),
        ("neg_nan", c(-QNAN, -1.0).0, c(-QNAN, -1.0).1, 1),
        ("nan_inf", c(QNAN, inf).0, c(QNAN, inf).1, 1),
        // The high halves are ignored.
        ("dirty_hi_lt", reg(-2.0, HI), reg(-1.0, 0), -1),
        ("dirty_hi_eq", reg(-0.0, 0), reg(0.0, HI), 0),
        ("dirty_hi_gt", reg(1.0, HI), reg(-1.0, !HI), 1),
    ]
}

#[cfg(test)]
pub mod check {
    use super::*;

    /// Every known answer matches the host's, and names are unique.
    pub fn cmp_known_answers<T: Copy + PartialEq + core::fmt::Debug>(
        op: fn(f32, f32) -> T,
        rows: &[CmpRow<T>],
    ) {
        for &(name, a, b, known) in rows {
            assert_eq!(op(low(a), low(b)), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::FUZZ_SEED;

    /// The default 256 draws with the fixed seed hit every class.
    #[test]
    fn every_class_drawn() {
        let mut rng = Rng::new(FUZZ_SEED);
        let mut counts = [0usize; CLASSES.len()];
        for _ in 0..256 {
            if let Some(i) = draw_class(&mut rng).0 {
                counts[i] += 1;
            }
        }
        for ((name, _), count) in CLASSES.iter().zip(counts) {
            assert!(count > 0, "class {name} never drawn");
        }
    }
}
