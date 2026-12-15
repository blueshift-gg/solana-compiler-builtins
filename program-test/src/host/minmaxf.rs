//! Host references, scenarios and the fuzz draw of the f32 minimum/maximum
//! libcalls (`fminimum_numf`, `fmaximum_numf`, `fminimumf`, `fmaximumf`).
//!
//! The references follow IEEE 754-2019 §9.6 and C23 7.12.12, written from
//! `f32::total_cmp` (which orders `-0 < +0`) and `is_nan`, not from the
//! builtins' algorithm. A NaN result is expected only as "some quiet NaN"
//! (`MODE_NAN`); every other result must match bit for bit, so the sign of a
//! zero result is checked.
//!
//! Payload: `[a][b][expected]`, one slot each; `a` and `b` are the argument
//! registers (the f32 bits in the low half, see [`super::f32class`]), and
//! `expected` the f32 result zero-extended: the builtin's whole `r0` is
//! compared with it (LLVM's callers take an f32 result as zero-extended).

use super::{
    encode,
    f32class::{clean, draw, low, reg, slot, CmpRow, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};
use crate::wire::{MODE_EXACT, MODE_NAN};

/// `a < b` in the IEEE order with `-0 < +0`, for non-NaN operands.
fn lt(a: f32, b: f32) -> bool {
    a.total_cmp(&b).is_lt()
}

/// `minimumNumber`: a NaN operand is ignored unless both are NaN.
pub fn minimum_num(a: f32, b: f32) -> f32 {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => f32::NAN,
        (true, false) => b,
        (false, true) => a,
        _ => {
            if lt(b, a) {
                b
            } else {
                a
            }
        }
    }
}

/// `maximumNumber`: a NaN operand is ignored unless both are NaN.
pub fn maximum_num(a: f32, b: f32) -> f32 {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => f32::NAN,
        (true, false) => b,
        (false, true) => a,
        _ => {
            if lt(a, b) {
                b
            } else {
                a
            }
        }
    }
}

/// `minimum`: NaN if either operand is NaN.
pub fn minimum(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() {
        f32::NAN
    } else {
        minimum_num(a, b)
    }
}

/// `maximum`: NaN if either operand is NaN.
pub fn maximum(a: f32, b: f32) -> f32 {
    if a.is_nan() || b.is_nan() {
        f32::NAN
    } else {
        maximum_num(a, b)
    }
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

/// `a, b` from the `f32class` draw; one time in eight `b = a`, one in eight
/// `b = -a` (so equal values and `±0` pairs are common); random high halves
/// one time in two.
pub fn fuzz(name: &str, op: fn(f32, f32) -> f32, rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    let b = match rng.below(8) {
        0 => a,
        1 => -a,
        _ => draw(rng),
    };
    let (ra, rb) = (slot(rng, a), slot(rng, b));
    data(name, op, ra, rb)
}

/// The f32 NaN result of the builtins (`f32::NAN`).
pub const NAN_BITS: u32 = 0x7FC0_0000;

/// The registers of the `dirty_hi` scenarios: the high halves set.
const HI: u32 = 0xDEAD_BEEF;

/// The scenarios shared by the four builtins: `(name, a, b, result of
/// minimum_num, minimum, maximum_num, maximum)`; each module picks its
/// column ([`rows`]).
#[rustfmt::skip]
fn table() -> Vec<(&'static str, u64, u64, [u32; 4])> {
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    let c = clean;
    let n = NAN_BITS;
    vec![
        ("lt", c(1.0, 2.0).0, c(1.0, 2.0).1, [0x3F80_0000, 0x3F80_0000, 0x4000_0000, 0x4000_0000]),
        ("gt", c(2.0, 1.0).0, c(2.0, 1.0).1, [0x3F80_0000, 0x3F80_0000, 0x4000_0000, 0x4000_0000]),
        ("eq", c(1.5, 1.5).0, c(1.5, 1.5).1, [0x3FC0_0000; 4]),
        ("both_neg", c(-1.0, -2.0).0, c(-1.0, -2.0).1, [0xC000_0000, 0xC000_0000, 0xBF80_0000, 0xBF80_0000]),
        ("both_neg_rev", c(-2.0, -1.0).0, c(-2.0, -1.0).1, [0xC000_0000, 0xC000_0000, 0xBF80_0000, 0xBF80_0000]),
        ("mixed_sign", c(1.0, -1.0).0, c(1.0, -1.0).1, [0xBF80_0000, 0xBF80_0000, 0x3F80_0000, 0x3F80_0000]),
        ("mixed_sign_rev", c(-1.0, 1.0).0, c(-1.0, 1.0).1, [0xBF80_0000, 0xBF80_0000, 0x3F80_0000, 0x3F80_0000]),
        ("zeros", c(0.0, -0.0).0, c(0.0, -0.0).1, [0x8000_0000, 0x8000_0000, 0, 0]),
        ("zeros_rev", c(-0.0, 0.0).0, c(-0.0, 0.0).1, [0x8000_0000, 0x8000_0000, 0, 0]),
        ("pos_zeros", c(0.0, 0.0).0, c(0.0, 0.0).1, [0; 4]),
        ("neg_zeros", c(-0.0, -0.0).0, c(-0.0, -0.0).1, [0x8000_0000; 4]),
        ("min_sub", c(MIN_SUB, 0.0).0, c(MIN_SUB, 0.0).1, [0, 0, 1, 1]),
        ("inf", c(inf, ninf).0, c(inf, ninf).1, [0xFF80_0000, 0xFF80_0000, 0x7F80_0000, 0x7F80_0000]),
        ("inf_max", c(inf, f32::MAX).0, c(inf, f32::MAX).1, [0x7F7F_FFFF, 0x7F7F_FFFF, 0x7F80_0000, 0x7F80_0000]),
        ("nan", c(QNAN, 1.0).0, c(QNAN, 1.0).1, [0x3F80_0000, n, 0x3F80_0000, n]),
        ("nan_right", c(-1.0, QNAN).0, c(-1.0, QNAN).1, [0xBF80_0000, n, 0xBF80_0000, n]),
        ("nan_both", reg(QNAN, 0), reg(f32::from_bits(0xFFC0_0001), 0), [n; 4]),
        ("snan", c(SNAN, ninf).0, c(SNAN, ninf).1, [0xFF80_0000, n, 0xFF80_0000, n]),
        ("snan_both", c(SNAN, SNAN).0, c(SNAN, SNAN).1, [n; 4]),
        ("neg_nan_right", c(ninf, -QNAN).0, c(ninf, -QNAN).1, [0xFF80_0000, n, 0xFF80_0000, n]),
        // The high halves are ignored, and the result is zero-extended.
        ("dirty_hi_lt", reg(-2.0, HI), reg(-1.0, !HI), [0xC000_0000, 0xC000_0000, 0xBF80_0000, 0xBF80_0000]),
        ("dirty_hi_zeros", reg(0.0, HI), reg(-0.0, HI), [0x8000_0000, 0x8000_0000, 0, 0]),
        ("dirty_hi_nan", reg(QNAN, HI), reg(2.0, !HI), [0x4000_0000, n, 0x4000_0000, n]),
        ("dirty_hi_nan_right", reg(2.0, !HI), reg(SNAN, HI), [0x4000_0000, n, 0x4000_0000, n]),
    ]
}

/// Which column of the shared table a builtin checks.
#[derive(Clone, Copy)]
pub enum Op {
    MinimumNum = 0,
    Minimum = 1,
    MaximumNum = 2,
    Maximum = 3,
}

/// The shared scenarios with `op`'s known result.
pub fn rows(op: Op) -> Vec<CmpRow<u32>> {
    table()
        .into_iter()
        .map(|(name, a, b, r)| (name, a, b, r[op as usize]))
        .collect()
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f32class::f;

    const VALUES: [f32; 14] = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        2.5,
        -2.5,
        f(1),
        f(0x8000_0001),
        f32::MAX,
        f32::MIN,
        f32::INFINITY,
        f32::NEG_INFINITY,
        QNAN,
        SNAN,
    ];

    /// The references against the host's own operations where those are
    /// specified: `f32::min`/`max` (the NaN rule; equal on everything but a
    /// `±0` pair, whose result Rust leaves open).
    #[test]
    fn against_host() {
        for a in VALUES {
            for b in VALUES {
                let zeros = a == 0.0 && b == 0.0;
                for (got, host) in [(minimum_num(a, b), a.min(b)), (maximum_num(a, b), a.max(b))] {
                    assert!(
                        got.to_bits() == host.to_bits()
                            || (got.is_nan() && host.is_nan())
                            || (zeros && got == host),
                        "{a} {b}"
                    );
                }
                if !(a.is_nan() || b.is_nan()) {
                    assert_eq!(minimum(a, b).to_bits(), minimum_num(a, b).to_bits());
                    assert_eq!(maximum(a, b).to_bits(), maximum_num(a, b).to_bits());
                } else {
                    assert!(minimum(a, b).is_nan() && maximum(a, b).is_nan());
                }
            }
        }
        assert_eq!(minimum_num(0.0, -0.0).to_bits(), (-0.0f32).to_bits());
        assert_eq!(minimum_num(-0.0, 0.0).to_bits(), (-0.0f32).to_bits());
        assert_eq!(maximum_num(0.0, -0.0).to_bits(), 0);
        assert_eq!(maximum_num(-0.0, 0.0).to_bits(), 0);
    }
}
