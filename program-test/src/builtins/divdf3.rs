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
//! `normal`, `vec_01`, `vec_02`, `vec_03`, `vec_15` and `vec_18`; Phase 3
//! compares division algorithms on these. `overflow_inf` and
//! `subnormal_result` also have normal operands but leave the normal range.
//! Every other scenario has a zero, infinite, NaN or subnormal operand.
//!
//! Exact ties do not exist for normal quotients: a tie needs a quotient `q`
//! with 54 significant bits, and then `a = q * b` has more than 53. The tie
//! scenario is therefore `subnormal_tie_even`, a subnormal dividend over a
//! power of two. `underflow_zero` is itself a half-ulp tie (min subnormal / 2
//! rounds to the even neighbour, 0).
//!
//! Half of the fuzz draws are quotients within a tiny fraction of an ulp of
//! a rounding midpoint (`f64class::near_div`). Uniformly random operands
//! almost never land there, so a wrong sticky bit would go unnoticed.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_binary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    measure_f64_binary(mode, r, |(a, b)| a / b)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{binary_fuzz_near, binary_scenarios, f, near_div, Row, MIN_SUB, QNAN, SNAN},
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

/// `a, b` near a rounding midpoint half of the time, from the `f64class`
/// draw otherwise; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    binary_fuzz_near("divdf3", op, near_div, rng)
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
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::check;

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
}
