//! Host references, scenarios and the fuzz draw of the f32 addition and
//! subtraction libcalls (`__addsf3`, `__subsf3`).
//!
//! The references are the host's own `a + b` and `a - b` on `f32`. A NaN
//! result is expected only as "some quiet NaN" (`MODE_NAN`); every other
//! result must match bit for bit, so the sign of a zero result is checked.
//!
//! Payload: `[a][b][expected]`, one slot each; `a` and `b` are the argument
//! registers (the f32 bits in the low half, see [`super::f32class`]), and
//! `expected` the f32 result zero-extended: the builtin's whole `r0` is
//! compared with it (LLVM's callers take an f32 result as zero-extended).

use super::{
    encode,
    f32class::{draw, low, slot, CmpRow},
    rng::Rng,
    Scenario,
};
use crate::wire::{MODE_EXACT, MODE_NAN};

/// `a + b` on the host.
pub fn add(a: f32, b: f32) -> f32 {
    a + b
}

/// `a - b` on the host.
pub fn sub(a: f32, b: f32) -> f32 {
    a - b
}

/// Instruction data for registers `a`, `b`: the expected result is `op` of
/// their low halves, zero-extended; `MODE_NAN` (any quiet NaN, zero-extended)
/// when that is a NaN.
pub fn data(name: &str, op: fn(f32, f32) -> f32, a: u64, b: u64) -> Vec<u8> {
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
    encode(name, mode, &payload)
}

/// One scenario per row (the answer column is the known result bits).
pub fn scenarios(name: &str, op: fn(f32, f32) -> f32, rows: &[CmpRow<u32>]) -> Vec<Scenario> {
    rows.iter()
        .map(|&(scenario, a, b, _)| Scenario {
            name: scenario,
            data: data(name, op, a, b),
        })
        .collect()
}

/// A second operand near `a`, so that the sum or difference rounds or
/// cancels: `a`'s exponent lowered by `0..=27` with a random significand, or
/// `±a` with its low significand bits changed.
fn near(rng: &mut Rng, a: f32) -> f32 {
    let bits = a.to_bits();
    let sign = if rng.bool() { 1 << 31 } else { 0 };
    let r = rng.next_u64() as u32;
    if rng.bool() {
        let e = (bits >> 23) & 0xFF;
        let e = e.saturating_sub(rng.below(28) as u32);
        f32::from_bits(sign | e << 23 | r & 0x7F_FFFF)
    } else {
        let mask = (1u32 << rng.below(24)) - 1;
        f32::from_bits(sign ^ (bits & !mask | r & mask))
    }
}

/// `a` from the `f32class` draw, `b` from it as well (one time in four),
/// `±a` (one in eight) or [`near`] `a`; random high halves one time in two.
pub fn fuzz(name: &str, op: fn(f32, f32) -> f32, rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    let b = match rng.below(8) {
        0 => a,
        1 => -a,
        2 | 3 => draw(rng),
        _ => near(rng, a),
    };
    let (a, b) = if rng.bool() { (a, b) } else { (b, a) };
    let (ra, rb) = (slot(rng, a), slot(rng, b));
    data(name, op, ra, rb)
}

#[cfg(test)]
pub mod check {
    use super::*;

    /// Every known answer matches the reference (any NaN for a NaN), and
    /// names are unique.
    pub fn known_answers(op: fn(f32, f32) -> f32, rows: &[CmpRow<u32>]) {
        for &(name, a, b, known) in rows {
            let got = op(low(a), low(b));
            assert!(
                got.to_bits() == known || (got.is_nan() && f32::from_bits(known).is_nan()),
                "{name}: reference {:#x}, known {known:#x}",
                got.to_bits()
            );
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
