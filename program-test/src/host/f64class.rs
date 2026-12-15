//! `f64` operand classes for the float builtins: the fuzz draw and the shared
//! host-side scenario/fuzz plumbing of `adddf3`, `subdf3`, `muldf3`, `divdf3`
//! and `negdf2`.

use super::{encode, rng::Rng, Scenario};
use crate::wire::{MODE_EXACT, MODE_NAN};

/// The `f64` with these bits (for scenario tables).
pub const fn f(bits: u64) -> f64 {
    f64::from_bits(bits)
}

pub const QNAN: f64 = f(0x7FF8_0000_0000_0000);
pub const SNAN: f64 = f(0x7FF0_0000_0000_0001);
pub const MIN_SUB: f64 = f(1);
pub const MAX_SUB: f64 = f(0x000F_FFFF_FFFF_FFFF);

const SIGN: u64 = 1 << 63;
const MANT: u64 = (1 << 52) - 1;

/// Signed with probability 1/2.
fn signed(rng: &mut Rng, bits: u64) -> f64 {
    f64::from_bits(if rng.bool() { bits | SIGN } else { bits })
}

/// The classes `draw` picks from. Every class except the infinities and the
/// zeros is randomly signed; `snan` is the single fixed signaling NaN.
/// A named generator of one class of `f64`.
pub type Class = (&'static str, fn(&mut Rng) -> f64);

pub const CLASSES: &[Class] = &[
    ("pos_zero", |_| 0.0),
    ("neg_zero", |_| -0.0),
    ("min_subnormal", |rng| signed(rng, 1)),
    ("subnormal", |rng| {
        let bits = 1 + rng.next_u64() % MANT;
        signed(rng, bits)
    }),
    ("max_subnormal", |rng| signed(rng, MANT)),
    ("min_normal", |rng| signed(rng, 1 << 52)),
    ("one", |rng| signed(rng, 0x3FF0_0000_0000_0000)),
    // Biased exponent within 2^±64 of one, so sums align and cancel often;
    // `max_normal` and the raw draws cover the extremes.
    ("normal", |rng| {
        let exp = 1023 - 64 + rng.below(129);
        let bits = exp << 52 | rng.next_u64() & MANT;
        signed(rng, bits)
    }),
    ("max_normal", |rng| signed(rng, 0x7FEF_FFFF_FFFF_FFFF)),
    ("inf", |_| f64::INFINITY),
    ("neg_inf", |_| f64::NEG_INFINITY),
    // Quiet NaN with a random sign and payload.
    ("qnan", |rng| {
        let bits = 0x7FF8_0000_0000_0000 | rng.next_u64() & (MANT >> 1);
        signed(rng, bits)
    }),
    ("snan", |_| f64::from_bits(0x7FF0_0000_0000_0001)),
];

/// One draw: the class index and its value, or `None` and raw random bits.
pub fn draw_class(rng: &mut Rng) -> (Option<usize>, f64) {
    if rng.bool() {
        let i = rng.below(CLASSES.len() as u64) as usize;
        (Some(i), (CLASSES[i].1)(rng))
    } else {
        (None, f64::from_bits(rng.next_u64()))
    }
}

/// A class value half of the time, raw random bits otherwise.
pub fn draw(rng: &mut Rng) -> f64 {
    draw_class(rng).1
}

/// `MODE_NAN` if the host result is a NaN (any NaN matches), else `MODE_EXACT`.
pub fn mode_for(expected: f64) -> u8 {
    if expected.is_nan() {
        MODE_NAN
    } else {
        MODE_EXACT
    }
}

/// Instruction data `[inputs…][expected]`, one slot each.
pub fn data(name: &str, mode: u8, inputs: &[f64], expected: f64) -> Vec<u8> {
    let payload: Vec<u8> = inputs
        .iter()
        .chain([&expected])
        .flat_map(|v| v.to_bits().to_le_bytes())
        .collect();
    encode(name, mode, &payload)
}

/// Comparison scenarios: `(scenario name, a, b, known answer of the predicate)`.
pub type CmpRow = (&'static str, f64, f64, bool);

/// Instruction data `[a][b][expected as a u64 slot]`.
pub fn cmp_data(name: &str, a: f64, b: f64, expected: bool) -> Vec<u8> {
    let mut payload: Vec<u8> = [a, b]
        .iter()
        .flat_map(|v| v.to_bits().to_le_bytes())
        .collect();
    payload.extend_from_slice(&u64::from(expected).to_le_bytes());
    encode(name, MODE_EXACT, &payload)
}

/// One scenario per row, the expected answer being the host's `op(a, b)`.
pub fn cmp_scenarios(name: &str, op: fn(f64, f64) -> bool, rows: &[CmpRow]) -> Vec<Scenario> {
    rows.iter()
        .map(|&(scenario, a, b, _)| Scenario {
            name: scenario,
            data: cmp_data(name, a, b, op(a, b)),
        })
        .collect()
}

/// `a, b` from the `f64` draw (one time in eight `b = a`, so equality is
/// common); the expected answer is the host's `op(a, b)`.
pub fn cmp_fuzz(name: &str, op: fn(f64, f64) -> bool, rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    let b = if rng.below(8) == 0 { a } else { draw(rng) };
    cmp_data(name, a, b, op(a, b))
}

/// The exact result of `__ledf2`, `__ltdf2`, `__eqdf2` and `__nedf2`
/// (compiler-builtins' `to_default_cmp_result`): `-1`, `0`, `1` for `a < b`,
/// `a == b` (`+0 == -0`), `a > b`, and `1` if either is NaN.
pub fn le_result(a: f64, b: f64) -> i64 {
    match a.partial_cmp(&b) {
        Some(core::cmp::Ordering::Less) => -1,
        Some(core::cmp::Ordering::Equal) => 0,
        Some(core::cmp::Ordering::Greater) | None => 1,
    }
}

/// The exact result of `__unorddf2`: `1` if either operand is NaN, else `0`.
pub fn unord_result(a: f64, b: f64) -> i64 {
    i64::from(a.is_nan() || b.is_nan())
}

/// Exact comparison scenarios: `(scenario name, a, b, known result)`.
pub type CmpExactRow = (&'static str, f64, f64, i64);

/// Instruction data `[a][b][expected as an i64 slot]`, compared exactly.
pub fn cmp_exact_data(name: &str, a: f64, b: f64, expected: i64) -> Vec<u8> {
    let mut payload: Vec<u8> = [a, b]
        .iter()
        .flat_map(|v| v.to_bits().to_le_bytes())
        .collect();
    payload.extend_from_slice(&expected.to_le_bytes());
    encode(name, MODE_EXACT, &payload)
}

/// One scenario per row, the expected result being the host's `op(a, b)`.
pub fn cmp_exact_scenarios(
    name: &str,
    op: fn(f64, f64) -> i64,
    rows: &[CmpExactRow],
) -> Vec<Scenario> {
    rows.iter()
        .map(|&(scenario, a, b, _)| Scenario {
            name: scenario,
            data: cmp_exact_data(name, a, b, op(a, b)),
        })
        .collect()
}

/// `a, b` as in [`cmp_fuzz`]; the expected result is the host's `op(a, b)`.
pub fn cmp_exact_fuzz(name: &str, op: fn(f64, f64) -> i64, rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    let b = if rng.below(8) == 0 { a } else { draw(rng) };
    cmp_exact_data(name, a, b, op(a, b))
}

/// The scenarios of `__ledf2`, `__ltdf2`, `__eqdf2` and `__nedf2` (one body,
/// so one table), with their known results.
#[rustfmt::skip]
pub fn le_rows() -> Vec<CmpExactRow> {
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    vec![
        ("gt", 2.0, 1.0, 1),
        ("eq", 1.0, 1.0, 0),
        ("lt", 1.0, 2.0, -1),
        ("both_neg", -1.0, -2.0, 1),
        ("both_neg_lt", -2.0, -1.0, -1),
        ("both_neg_eq", -1.0, -1.0, 0),
        ("signed_zeros", 0.0, -0.0, 0),
        ("signed_zeros_rev", -0.0, 0.0, 0),
        ("mixed_sign", 1.0, -1.0, 1),
        ("mixed_sign_rev", -1.0, 1.0, -1),
        ("inf", inf, f64::MAX, 1),
        ("max_ninf", f64::MAX, ninf, 1),
        ("inf_inf", inf, inf, 0),
        ("ninf_ninf", ninf, ninf, 0),
        ("ninf_inf", ninf, inf, -1),
        ("min_sub", MIN_SUB, 0.0, 1),
        ("neg_min_sub", -MIN_SUB, 0.0, -1),
        ("nan", QNAN, 1.0, 1),
        ("nan_right", 1.0, QNAN, 1),
        ("nan_both", QNAN, QNAN, 1),
        ("snan", SNAN, 1.0, 1),
        ("neg_nan", -QNAN, -1.0, 1),
        ("nan_inf", QNAN, inf, 1),
    ]
}

/// `(scenario name, a, b, known result bits)`. A known result is checked
/// against the host in the tests (any NaN matches a NaN); `None` takes the
/// host's result as the answer.
pub type Row = (&'static str, f64, f64, Option<u64>);

/// One scenario per row, the expected result being the host's `op(a, b)`.
pub fn binary_scenarios(name: &str, op: fn(f64, f64) -> f64, rows: &[Row]) -> Vec<Scenario> {
    rows.iter()
        .map(|&(scenario, a, b, _)| {
            let expected = op(a, b);
            Scenario {
                name: scenario,
                data: data(name, mode_for(expected), &[a, b], expected),
            }
        })
        .collect()
}

pub fn binary_fuzz(name: &str, op: fn(f64, f64) -> f64, rng: &mut Rng) -> Vec<u8> {
    let (a, b) = (draw(rng), draw(rng));
    binary_data(name, op, a, b)
}

/// Instruction data for `op(a, b)` with the host's result as the answer.
pub fn binary_data(name: &str, op: fn(f64, f64) -> f64, a: f64, b: f64) -> Vec<u8> {
    let expected = op(a, b);
    data(name, mode_for(expected), &[a, b], expected)
}

/// Half of the draws from `near`, the other half from the class draw.
pub fn binary_fuzz_near(
    name: &str,
    op: fn(f64, f64) -> f64,
    near: fn(&mut Rng) -> (f64, f64),
    rng: &mut Rng,
) -> Vec<u8> {
    if rng.bool() {
        let (a, b) = near(rng);
        binary_data(name, op, a, b)
    } else {
        binary_fuzz(name, op, rng)
    }
}

/// The inverse of odd `x` modulo 2^64 (Newton's iteration; each step doubles
/// the number of correct low bits, starting from 3).
fn inverse_mod_2_64(x: u64) -> u64 {
    debug_assert!(x & 1 == 1);
    let mut y = x;
    for _ in 0..5 {
        y = y.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(y)));
    }
    y
}

/// A signed offset of random magnitude: `±[1, 2^k)` with `k` uniform in
/// `1..=max_bits`, so tiny offsets are as common as large ones.
fn offset(rng: &mut Rng, max_bits: u64) -> i128 {
    let k = 1 + rng.below(max_bits);
    let t = 1 + rng.next_u64() % ((1u64 << k) - 1).max(1);
    if rng.bool() {
        -(t as i128)
    } else {
        t as i128
    }
}

/// `s · 2^e`, randomly signed; `s < 2^53` so it is exact while the result is
/// normal (the callers keep `e` within ±64 of the significand's scale).
fn scaled(rng: &mut Rng, s: u64, e: i32) -> f64 {
    debug_assert!(s < 1 << 53);
    let x = s as f64 * f(((e + 1023) as u64) << 52);
    if rng.bool() {
        -x
    } else {
        x
    }
}

/// Integer significands `(a, b, m, t)` with `a · 2^54 = m · b − t`, `m` an
/// odd 54-bit integer (a midpoint between two adjacent 53-bit significands),
/// `0 < b < 2^53`, `a < 2^53` and `t != 0` small. So `a / b · 2^54 = m −
/// t / b`: the quotient is `|t| / b` of half an ulp away from the midpoint,
/// below it for `t > 0` and above it for `t < 0`.
///
/// Found by solving `m · b ≡ t (mod 2^54)` for `b` (`m` is odd, hence
/// invertible) and rejecting `b ≥ 2^53`. Rounding `m · b` to 53 bits instead
/// would leave the quotient anywhere within about ±1/2 ulp of the midpoint.
pub fn near_div_parts(rng: &mut Rng) -> (u64, u64, u64, i128) {
    const MASK54: u64 = (1 << 54) - 1;
    loop {
        let m = 1 << 53 | rng.next_u64() & ((1 << 53) - 1) | 1;
        let t = offset(rng, 50);
        let b = (t as u64).wrapping_mul(inverse_mod_2_64(m)) & MASK54;
        if b == 0 || b >= 1 << 53 {
            continue;
        }
        let num = (m as u128 * b as u128) as i128 - t;
        let num = num as u128;
        debug_assert!(num & u128::from(MASK54) == 0);
        let a = (num >> 54) as u64;
        if a == 0 || a >= 1 << 53 {
            continue;
        }
        return (a, b, m, t);
    }
}

/// `divdf3` operands whose quotient lies just above or below a rounding
/// midpoint (see [`near_div_parts`]), randomly signed and scaled so that
/// the quotient is normal.
pub fn near_div(rng: &mut Rng) -> (f64, f64) {
    let (a, b, _, _) = near_div_parts(rng);
    let ea = rng.below(129) as i32 - 64 - 52;
    let eb = rng.below(129) as i32 - 64 - 52;
    (scaled(rng, a, ea), scaled(rng, b, eb))
}

/// `divdf3` operands whose quotient is a subnormal rounding midpoint
/// `(u + 1/2) · 2^-1074` (an exact tie when `b` is a power of two, within
/// about half a unit of it otherwise), for `u < 2^52` drawn uniformly, small,
/// or `2^52 - 1` (the tie just below `MIN_POSITIVE`, which rounds up to it).
///
/// `v = (2u + 1) · 2^-1074` is exact (its bits are `2u + 1`), `b = ±m · 2^j`
/// with `j` in `1..=200`, and `a = v · (b / 2)` is the host's rounding of
/// `(u + 1/2) · 2^-1074 · b`, exact when `m = 1`. Exact ties of a quotient
/// only exist among subnormal results, so [`near_div`] (normal quotients)
/// never draws one.
pub fn near_div_subnormal(rng: &mut Rng) -> (f64, f64) {
    let u = match rng.below(4) {
        0 => (1 << 52) - 1,
        1 => rng.below(1 << 8),
        _ => rng.next_u64() & MANT,
    };
    let m = if rng.bool() {
        1 << 52
    } else {
        1 << 52 | rng.next_u64() & MANT
    };
    let j = 1 + rng.below(200);
    let b = signed(rng, (1023 + j) << 52 | m & MANT);
    let a = f(2 * u + 1) * (b / 2.0);
    (if rng.bool() { -a } else { a }, b)
}

/// Integer significands `(a, b, k)` whose exact product `p` has `53 + k`
/// bits, so rounding it to 53 bits discards its low `k` bits, and those are
/// `2^(k-1) + t` for a small signed `t`: `p` lies on or near the midpoint
/// between two 53-bit significands.
///
/// One draw in eight is an exact tie (`t = 0`): two odd factors whose
/// product has exactly 54 bits, each shifted up to 53 bits. Otherwise `a`
/// is odd with 53 bits and `b ≡ (2^(k-1) + t) · a⁻¹ (mod 2^k)` for `k` 52
/// or 53, rejecting draws whose product has the wrong length.
pub fn near_mul_parts(rng: &mut Rng) -> (u64, u64, u32) {
    let bits = |x: u128| 128 - x.leading_zeros();
    loop {
        let (a, b) = if rng.below(8) == 0 {
            let ra = 1 + rng.below(53) as u32;
            let a = 1 << (ra - 1) | rng.next_u64() & ((1 << (ra - 1)) - 1) | 1;
            let (lo, hi) = ((1u64 << 53).div_ceil(a), ((1u64 << 54) - 1) / a);
            if lo > hi {
                continue;
            }
            let b = (lo + rng.below(hi - lo + 1)) | 1;
            if b >= 1 << 53 || bits(a as u128 * b as u128) != 54 {
                continue;
            }
            let shift = |x: u64| x << (53 - bits(x.into()));
            (shift(a), shift(b))
        } else {
            let a = 1 << 52 | rng.next_u64() & ((1 << 52) - 1) | 1;
            let k = 52 + rng.below(2) as u32;
            let mask = (1u64 << k) - 1;
            let low = ((1i128 << (k - 1)) + offset(rng, 48)) as u64 & mask;
            (a, low.wrapping_mul(inverse_mod_2_64(a)) & mask)
        };
        if b == 0 {
            continue;
        }
        let k = bits(a as u128 * b as u128) - 53;
        let low = (a as u128 * b as u128) & ((1 << k) - 1);
        if (low as i128 - (1 << (k - 1))).unsigned_abs() >= 1 << 48 {
            continue;
        }
        return (a, b, k);
    }
}

/// `muldf3` operands whose exact product lies on or near a rounding midpoint
/// (see [`near_mul_parts`]), randomly signed and scaled so that the product
/// is normal.
pub fn near_mul(rng: &mut Rng) -> (f64, f64) {
    let (a, b, _) = near_mul_parts(rng);
    let ea = rng.below(129) as i32 - 64 - 52;
    let eb = rng.below(129) as i32 - 64 - 52;
    (scaled(rng, a, ea), scaled(rng, b, eb))
}

#[cfg(test)]
pub mod check {
    use super::*;

    /// Every known result matches the host's, and names are unique.
    pub fn known_answers(op: fn(f64, f64) -> f64, rows: &[Row]) {
        for &(name, a, b, known) in rows {
            let got = op(a, b);
            if let Some(known) = known {
                let known = f64::from_bits(known);
                assert!(
                    got.to_bits() == known.to_bits() || (got.is_nan() && known.is_nan()),
                    "{name}: host {:#x}, known {:#x}",
                    got.to_bits(),
                    known.to_bits()
                );
            }
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    /// Every known answer matches the host's, and names are unique.
    pub fn cmp_known_answers(op: fn(f64, f64) -> bool, rows: &[CmpRow]) {
        for &(name, a, b, known) in rows {
            assert_eq!(op(a, b), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    /// Every exact known answer matches the host's, and names are unique.
    pub fn cmp_exact_known_answers(op: fn(f64, f64) -> i64, rows: &[CmpExactRow]) {
        for &(name, a, b, known) in rows {
            assert_eq!(op(a, b), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    /// The comparison rows contain exactly `names` among the non-`vec_NN` scenarios.
    pub fn cmp_named(rows: &[CmpRow], names: &[&str]) {
        let mut have: Vec<_> = rows
            .iter()
            .map(|r| r.0)
            .filter(|n| !n.starts_with("vec_"))
            .collect();
        let mut want = names.to_vec();
        have.sort();
        want.sort();
        assert_eq!(have, want);
    }

    /// The rows contain exactly `names` among the non-`vec_NN` scenarios.
    pub fn named(rows: &[Row], names: &[&str]) {
        let mut have: Vec<_> = rows
            .iter()
            .map(|r| r.0)
            .filter(|n| !n.starts_with("vec_"))
            .collect();
        let mut want = names.to_vec();
        have.sort();
        want.sort();
        assert_eq!(have, want);
    }

    /// `x = ±mant · 2^exp` with `mant` the integer significand.
    pub fn parts(x: f64) -> (i128, i32) {
        let bits = x.to_bits();
        let e = (bits >> 52 & 0x7FF) as i32;
        let m = (bits & MANT) as i128 | if e == 0 { 0 } else { 1 << 52 };
        (
            if bits & SIGN != 0 { -m } else { m },
            if e == 0 { -1074 } else { e - 1075 },
        )
    }

    /// `m` (the exact unrounded significand) has more than 53 bits and the
    /// bits below the 53rd are exactly `100…0`: a half-ulp tie.
    pub fn assert_tie(m: u128) {
        let bits = 128 - m.leading_zeros();
        assert!(bits > 53, "fewer than 54 bits");
        let low = m & ((1u128 << (bits - 53)) - 1);
        assert_eq!(low, 1u128 << (bits - 54), "not an exact half-ulp tie");
    }

    /// `a + b` computed exactly in integers.
    pub fn exact_sum(a: f64, b: f64) -> u128 {
        let ((ma, ea), (mb, eb)) = (parts(a), parts(b));
        let e = ea.min(eb);
        let s = (ma << (ea - e)) + (mb << (eb - e));
        s.unsigned_abs()
    }

    /// `a * b` computed exactly in integers.
    pub fn exact_product(a: f64, b: f64) -> u128 {
        (parts(a).0 * parts(b).0).unsigned_abs()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::FUZZ_SEED;

    /// The default 256 draws with the fixed seed hit every class; prints the counts.
    #[test]
    fn every_class_drawn() {
        let mut rng = Rng::new(FUZZ_SEED);
        let mut counts = [0usize; CLASSES.len()];
        let mut raw = 0;
        for _ in 0..256 {
            match draw_class(&mut rng).0 {
                Some(i) => counts[i] += 1,
                None => raw += 1,
            }
        }
        for ((name, _), count) in CLASSES.iter().zip(counts) {
            println!("{name}: {count}");
            assert!(count > 0, "class {name} never drawn");
        }
        println!("raw bits: {raw}");
        assert!(raw > 0);
    }

    /// `near_div_parts` holds its identity, the host rounds its quotients to
    /// the neighbour the sign of `t` says, and most draws sit within 2^-22
    /// of half an ulp of the midpoint (the regime a sticky-bit bug lives in).
    #[test]
    fn near_div_is_near_a_midpoint() {
        let mut rng = Rng::new(FUZZ_SEED);
        let (mut tiny, total) = (0, 2000);
        for _ in 0..total {
            let (a, b, m, t) = near_div_parts(&mut rng);
            assert_eq!(m & 1, 1);
            assert_eq!(
                (a as u128) << 54,
                (m as u128 * b as u128).wrapping_sub(t as u128)
            );
            if t.unsigned_abs() < u128::from(b) {
                let q = a as f64 / b as f64 * f(1076 << 52); // · 2^53
                let want = (m >> 1) + u64::from(t < 0);
                assert_eq!(q, want as f64, "a {a} b {b} m {m} t {t}");
            }
            if t.unsigned_abs() << 22 < u128::from(b) {
                tiny += 1;
            }
            let (x, y) = near_div(&mut rng);
            assert!((x / y).is_normal());
        }
        println!("within 2^-22 half-ulp of a midpoint: {tiny}/{total}");
        assert!(tiny * 4 > total);
    }

    /// `near_mul_parts` products have `53 + k` bits and low `k` bits
    /// `2^(k-1) + t`; the `t = 0` draws are exact ties.
    #[test]
    fn near_mul_is_near_a_midpoint() {
        let mut rng = Rng::new(FUZZ_SEED);
        let (mut ties, total) = (0, 2000);
        for _ in 0..total {
            let (a, b, k) = near_mul_parts(&mut rng);
            let p = a as u128 * b as u128;
            assert_eq!(128 - p.leading_zeros(), 53 + k);
            let low = (p & ((1 << k) - 1)) as i128 - (1 << (k - 1));
            assert!(low.unsigned_abs() < 1 << 48, "{low}");
            if low == 0 {
                check::assert_tie(p);
                ties += 1;
            }
            let (x, y) = near_mul(&mut rng);
            assert!((x * y).is_normal());
        }
        println!("exact ties: {ties}/{total}");
        assert!(ties > 0);
    }

    /// The class names are exactly this list, in this order.
    #[test]
    fn class_names() {
        let names: Vec<_> = CLASSES.iter().map(|c| c.0).collect();
        assert_eq!(
            names,
            [
                "pos_zero",
                "neg_zero",
                "min_subnormal",
                "subnormal",
                "max_subnormal",
                "min_normal",
                "one",
                "normal",
                "max_normal",
                "inf",
                "neg_inf",
                "qnan",
                "snan",
            ]
        );
    }

    /// Each class generator yields values of its class.
    #[test]
    fn classes_are_what_they_say() {
        let mut rng = Rng::new(FUZZ_SEED);
        for _ in 0..200 {
            for &(name, gen) in CLASSES {
                let x = gen(&mut rng);
                let ok = match name {
                    "pos_zero" => x.to_bits() == 0,
                    "neg_zero" => x.to_bits() == SIGN,
                    "min_subnormal" => x.abs().to_bits() == 1,
                    "subnormal" => x.is_subnormal(),
                    "max_subnormal" => x.abs().to_bits() == MANT,
                    "min_normal" => x.abs() == f64::MIN_POSITIVE,
                    "one" => x.abs() == 1.0,
                    "normal" => x.is_normal(),
                    "max_normal" => x.abs() == f64::MAX,
                    "inf" => x == f64::INFINITY,
                    "neg_inf" => x == f64::NEG_INFINITY,
                    "qnan" => x.is_nan() && x.to_bits() >> 51 & 1 == 1,
                    "snan" => x.to_bits() == 0x7FF0_0000_0000_0001,
                    _ => unreachable!(),
                };
                assert!(ok, "{name}: {:#x}", x.to_bits());
            }
        }
    }
}
