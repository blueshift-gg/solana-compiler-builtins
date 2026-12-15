//! `__divdf3`: f64 division.
//!
//! Payload: `[a: f64][b: f64][expected: f64]`, one slot each. The expected
//! result is the host's own `a / b`; it matches bit-exactly (including the
//! sign of zero) unless it is a NaN, in which case any NaN matches
//! (`MODE_NAN`). `run` applies the Rust operator to black-boxed operands, so
//! LLVM lowers it to the `__divdf3` libcall.
//!
//! `vec_NN` are the vectors of the former `test_divdf3` tests, numbered by
//! their position there; a vector that coincides with a named scenario carries
//! its name instead.
//!
//! The scenarios with two normal operands and a normal quotient are
//! `normal`, `vec_01`, `vec_02`, `vec_03`, `vec_15`, `vec_18`,
//! `just_below_binade`, `max_quotient_significand` and
//! `exact_power_of_two`. The division algorithms were selected on the 6
//! original ones (`normal`, `vec_01`, `vec_02`, `vec_03`, `vec_15`,
//! `vec_18`); the other 3 were added later.
//! `overflow_inf`, `subnormal_result`, `max_subnormal_result` and
//! `max_finite_quotient` also have normal operands but leave the normal
//! range (or sit at its very top).
//! Every other scenario has a zero, infinite, NaN or subnormal operand.
//!
//! Exact ties do not exist for normal quotients: a tie needs a quotient `q`
//! with 54 significant bits, and then `a = q * b` has more than 53. The tie
//! scenario is therefore `subnormal_tie_even`, a subnormal dividend over a
//! power of two. `underflow_zero` is itself a half-ulp tie (min subnormal / 2
//! rounds to the even neighbour, 0).
//!
//! A quotient of two normal numbers can never round across a power of two:
//! with 53-bit significands `ma / mb`, an inexact quotient is at least
//! `1 / mb > 2^-53` (relative) away from the power of two, more than the half
//! ulp (`2^-54` below `2^k`, `2^-53` below `2^(k+1)`). `just_below_binade` and
//! `max_finite_quotient` therefore pin the closest near misses: the result is
//! the neighbour below a power of two (`max_finite_quotient`: `f64::MAX`) with
//! the all-ones significand, and `max_subnormal_result` the largest subnormal.
//!
//! Three quarters of the fuzz draws are quotients on or near a rounding
//! midpoint: half of all draws within a tiny fraction of an ulp of a normal
//! midpoint (`f64class::near_div`), a quarter on or near a subnormal one
//! (`f64class::near_div_subnormal`, exact ties included, some of them
//! rounding up to `MIN_POSITIVE`). The last quarter comes from the
//! `f64class` draw. Uniformly random operands almost never land near a
//! midpoint, so a wrong sticky bit or a lost carry would go unnoticed.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_binary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    measure_f64_binary(mode, r, |(a, b)| a / b)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{
        binary_data, binary_fuzz, binary_scenarios, f, near_div, near_div_subnormal, Row, MIN_SUB,
        QNAN, SNAN,
    },
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
fn op(a: f64, b: f64) -> f64 {
    a / b
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    binary_scenarios("divdf3", op, &rows())
}

/// `a, b` near a normal rounding midpoint half of the time, on or near a
/// subnormal one (ties included) a quarter of the time, from the `f64class`
/// draw otherwise; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (a, b) = match rng.below(4) {
        0 | 1 => near_div(rng),
        2 => near_div_subnormal(rng),
        _ => return binary_fuzz("divdf3", op, rng),
    };
    binary_data("divdf3", op, a, b)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    vec![
        ("vec_01", 7.0, 2.0, Some(0x400C_0000_0000_0000)),
        ("vec_02", -9.0, 4.0, Some(0xC002_0000_0000_0000)),
        ("vec_03", 1.0, 3.0, Some(0x3FD5_5555_5555_5555)),
        ("inf_operand", f64::INFINITY, 2.0, Some(0x7FF0_0000_0000_0000)),
        ("vec_05", f64::NEG_INFINITY, -2.0, Some(0x7FF0_0000_0000_0000)),
        ("vec_06", 2.0, f64::INFINITY, Some(0)),
        ("vec_07", -2.0, f64::INFINITY, Some(0x8000_0000_0000_0000)),
        ("zero_operand", 1.0, 0.0, Some(0x7FF0_0000_0000_0000)),
        ("vec_09", 1.0, -0.0, Some(0xFFF0_0000_0000_0000)),
        ("vec_10", -0.0, -3.0, Some(0)),
        ("zero_div_zero", 0.0, 0.0, Some(0x7FF8_0000_0000_0000)),
        ("inf_div_inf", f64::INFINITY, f64::INFINITY, Some(0x7FF8_0000_0000_0000)),
        ("nan_operand", QNAN, 1.0, Some(0x7FF8_0000_0000_0000)),
        ("overflow_inf", f64::MAX, 0.5, Some(0x7FF0_0000_0000_0000)),
        ("vec_15", f64::MAX, f64::MAX, Some(0x3FF0_0000_0000_0000)),
        ("subnormal_result", f64::MIN_POSITIVE, 2.0, Some(0x0008_0000_0000_0000)),
        ("subnormal_operand", MIN_SUB, MIN_SUB, Some(0x3FF0_0000_0000_0000)),
        ("vec_18", 1.0, f(0x3FF0_0000_0000_0001), Some(0x3FEF_FFFF_FFFF_FFFE)),
        ("underflow_zero", MIN_SUB, 2.0, Some(0)),
        ("normal", std::f64::consts::PI, std::f64::consts::E, None),
        ("subnormal_tie_even", f(3), 2.0, Some(2)),
        ("snan_operand", SNAN, 2.0, Some(0x7FF8_0000_0000_0000)),
        // a = 1 - 2^-52, b = 1 - 2^-53 (significands 2^53-2 and 2^53-1): the
        // exact quotient is 1 - 2^-53 - 2^-106 - ..., the closest a quotient
        // of normal operands gets to 1 from below without being exact. The
        // significand ratio is below 1, so the result exponent is one less
        // than the exponents' difference, and the result is 1 - 2^-53, the
        // neighbour of 1.0; there is no carry into the exponent.
        ("just_below_binade", f(0x3FEF_FFFF_FFFF_FFFE), f(0x3FEF_FFFF_FFFF_FFFF), Some(0x3FEF_FFFF_FFFF_FFFF)),
        // a = 2 - 2^-52 (all-ones significand), b = 1: the largest significand
        // ratio, an exact quotient of 53 one bits.
        ("max_quotient_significand", f(0x3FFF_FFFF_FFFF_FFFF), 1.0, Some(0x3FFF_FFFF_FFFF_FFFF)),
        // MIN_POSITIVE / (1 + 2^-52) = (2^52 - 1 + 2^-52) units of 2^-1074:
        // the exact quotient is a hair above the largest subnormal, which is
        // the rounded result, one ulp below MIN_POSITIVE.
        ("max_subnormal_result", f64::MIN_POSITIVE, f(0x3FF0_0000_0000_0001), Some(0x000F_FFFF_FFFF_FFFF)),
        // a = 8 * pi (exact scaling), b = pi: the quotient is exactly 8.
        ("exact_power_of_two", std::f64::consts::PI * 8.0, std::f64::consts::PI, Some(0x4020_0000_0000_0000)),
        // a = MAX - 2^971 (significand 2^53-2), b = 1 - 2^-53 (2^53-1): the
        // exact quotient is 2^1024 - 2^971 - ~2^918, a hair below MAX, so the
        // result is MAX and not infinity: the closest a quotient of normal
        // operands gets to 2^1024 without being exact.
        ("max_finite_quotient", f(0x7FEF_FFFF_FFFF_FFFE), f(0x3FEF_FFFF_FFFF_FFFF), Some(0x7FEF_FFFF_FFFF_FFFF)),
        // a = (2^53 - 1) * 2^-1074 (the smallest exponent, all-ones
        // significand), b = 2: the quotient (2^52 - 1/2) * 2^-1074 is an
        // exact tie between the largest subnormal (odd) and MIN_POSITIVE
        // (even), so rounding carries into the exponent field.
        ("round_up_to_min_positive", f(0x001F_FFFF_FFFF_FFFF), 2.0, Some(0x0010_0000_0000_0000)),
        // The longest path (lean/Builtins/Float/Divdf3/Worst.lean): two subnormal
        // operands, numerator >= denominator, no correction step, and a tie of
        // `discarded` and `halfway` broken by a nonzero remainder.
        ("worst_cu", f(0x0000_0007_80A6_45D3), f(0x0000_0000_12B3_F6BA), Some(0x4059_AC4C_1CAF_E597)),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::{check, MAX_SUB};

    #[test]
    fn known_answers() {
        check::known_answers(op, &rows());
    }

    #[test]
    fn scenario_names() {
        check::named(
            &rows(),
            &[
                "normal",
                "subnormal_tie_even",
                "subnormal_operand",
                "subnormal_result",
                "overflow_inf",
                "underflow_zero",
                "nan_operand",
                "snan_operand",
                "inf_operand",
                "zero_operand",
                "zero_div_zero",
                "inf_div_inf",
                "just_below_binade",
                "max_quotient_significand",
                "max_subnormal_result",
                "exact_power_of_two",
                "max_finite_quotient",
                "round_up_to_min_positive",
                "worst_cu",
            ],
        );
    }

    /// `subnormal_tie_even` is an exact half-ulp tie in units of the smallest
    /// subnormal: `a / b` is an odd number of half units, computed exactly
    /// in integers (`a` is subnormal, `b` a power of two).
    #[test]
    fn tie_is_exact() {
        let (_, a, b, _) = rows()
            .into_iter()
            .find(|r| r.0 == "subnormal_tie_even")
            .unwrap();
        assert!(a.is_subnormal());
        let (ma, _) = check::parts(a);
        let (mb, eb) = check::parts(b);
        assert_eq!(mb.count_ones(), 1, "divisor is a power of two");
        // a / b in units of 2^-1074 is ma / 2^k.
        let k = eb + mb.trailing_zeros() as i32;
        assert!(k > 0);
        let half = 1i128 << (k - 1);
        assert_eq!(
            ma & ((1 << k) - 1),
            half,
            "remainder is exactly half a unit"
        );
    }

    fn row(name: &str) -> (f64, f64, f64) {
        let (_, a, b, _) = rows().into_iter().find(|r| r.0 == name).unwrap();
        (a, b, a / b)
    }

    /// The result sits just below 1.0 (all-ones significand, exponent not
    /// carried) although the operand exponents are equal, and the exact
    /// quotient is strictly below the result (`r * b > a`).
    #[test]
    fn just_below_binade() {
        let (a, b, q) = row("just_below_binade");
        assert!(a.is_normal() && b.is_normal() && q.is_normal());
        assert_eq!(a.to_bits() >> 52, b.to_bits() >> 52, "equal exponents");
        assert_eq!(q.to_bits() & ((1 << 52) - 1), (1 << 52) - 1);
        assert!(q < 1.0 && f(q.to_bits() + 1) == 1.0);
        // q*b is computed exactly in integers: q = mq*2^eq etc.
        let (ma, ea) = check::parts(a);
        let (mb, eb) = check::parts(b);
        let (mq, eq) = check::parts(q);
        // exact quotient ma/mb * 2^(ea-eb) vs mq * 2^eq: compare ma * 2^s
        // with mq * mb (shift s = ea - eb - eq).
        let s = ea - eb - eq;
        assert!(s >= 0);
        assert!(ma << s < mq * mb, "exact quotient is below the result");
    }

    #[test]
    fn max_significand() {
        let (a, b, q) = row("max_quotient_significand");
        assert!(a.is_normal() && b.is_normal() && q.is_normal());
        assert_eq!(q.to_bits() & ((1 << 52) - 1), (1 << 52) - 1);
        assert_eq!(q * b, a, "exact");
    }

    #[test]
    fn max_subnormal_result() {
        let (a, b, q) = row("max_subnormal_result");
        assert!(a.is_normal() && b.is_normal());
        assert!(q.is_subnormal());
        assert_eq!(
            f(q.to_bits() + 1),
            f64::MIN_POSITIVE,
            "neighbour of MIN_POSITIVE"
        );
        // Exact quotient is above the result: q * b > a is false in floats,
        // so check in integers: a = 2^-1022, so a / b > q  <=>  2^-1022 > q * b.
        let (mq, _) = check::parts(q);
        let (mb, _) = check::parts(b);
        assert_eq!(a, f64::MIN_POSITIVE);
        // q = mq * 2^-1074, b = mb * 2^-52, a = 2^52 * 2^-1074.
        assert!(
            mq * mb < 1i128 << (52 + 52),
            "exact quotient is above the result"
        );
    }

    #[test]
    fn power_of_two() {
        let (a, b, q) = row("exact_power_of_two");
        assert!(a.is_normal() && b.is_normal() && q.is_normal());
        assert_eq!(q.to_bits() & ((1 << 52) - 1), 0, "power of two");
        assert_eq!(q * b, a, "exact");
        assert_ne!(
            b.to_bits() & ((1 << 52) - 1),
            0,
            "divisor is not itself a power of two"
        );
    }

    #[test]
    fn max_finite_quotient() {
        let (a, b, q) = row("max_finite_quotient");
        assert!(a.is_normal() && b.is_normal());
        assert_eq!(q, f64::MAX);
        let (ma, ea) = check::parts(a);
        let (mb, eb) = check::parts(b);
        let (mq, eq) = check::parts(q);
        // exact ma/mb * 2^(ea-eb) is below mq * 2^eq
        let s = ea - eb - eq;
        assert!(s >= 0 && ma << s < mq * mb);
    }

    /// The quotient is exactly halfway between the largest subnormal and
    /// `MIN_POSITIVE`, and the tie goes to `MIN_POSITIVE` (even significand).
    #[test]
    fn round_up_to_min_positive() {
        let (a, b, q) = row("round_up_to_min_positive");
        assert!(a.is_normal() && b == 2.0);
        // a = (2^53 - 1) * 2^-1074, so a / b = (2^52 - 1/2) * 2^-1074.
        assert_eq!(check::parts(a), ((1 << 53) - 1, -1074));
        assert_eq!(q, f64::MIN_POSITIVE);
        assert_eq!(f(q.to_bits() - 1), MAX_SUB, "the odd neighbour below");
    }

    /// `near_div_subnormal` quotients are at most `MIN_POSITIVE` (the u = 0
    /// ties round to zero); with a power-of-two divisor they are exact ties,
    /// and some of those round up to `MIN_POSITIVE`.
    #[test]
    fn near_div_subnormal_ties() {
        use crate::host::{f64class::near_div_subnormal, rng::Rng};
        let mut rng = Rng::new(1);
        let (mut ties, mut to_min_positive) = (0, 0);
        for _ in 0..10_000 {
            let (a, b) = near_div_subnormal(&mut rng);
            let q = (a / b).abs();
            assert!(q <= f64::MIN_POSITIVE, "{a:e} / {b:e}");
            let (mb, eb) = check::parts(b.abs());
            if mb != 1 << 52 {
                continue;
            }
            // a / b in units of 2^-1074 is ma * 2^(ea - eb - 52 + 1074) =
            // ma / 2^k: a tie when the low k bits of ma are 100...0.
            let (ma, ea) = check::parts(a.abs());
            let k = eb + 52 - 1074 - ea;
            assert!(k >= 1, "{a:e} / {b:e}");
            assert_eq!(ma & ((1 << k) - 1), 1 << (k - 1), "{a:e} / {b:e}");
            ties += 1;
            if q == f64::MIN_POSITIVE {
                to_min_positive += 1;
            }
        }
        assert!(
            ties > 1000 && to_min_positive > 100,
            "{ties} {to_min_positive}"
        );
    }
}
