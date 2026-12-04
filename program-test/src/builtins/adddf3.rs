//! `__adddf3`: f64 addition.
//!
//! Payload: `[a: f64][b: f64][expected: f64]`, one slot each. The expected
//! result is the host's own `a + b`; it matches bit-exactly (including the
//! sign of zero) unless it is a NaN, in which case any NaN matches
//! (`MODE_NAN`). `run` applies the Rust operator to black-boxed operands, so
//! LLVM lowers it to the `__adddf3` libcall.
//!
//! `vec_NN` are the vectors of the former `test_adddf3` tests, numbered by
//! their position there; a vector that coincides with a named scenario carries
//! its name instead.
//!
//! Add and sub cannot round a nonzero exact result to zero, so
//! `underflow_zero` there is the smallest exact cancellation
//! (`MIN_SUB - MIN_SUB`), distinct from `cancel_to_zero`.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_binary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    measure_f64_binary(mode, r, |(a, b)| a + b)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{binary_fuzz, binary_scenarios, f, Row, MAX_SUB, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
fn op(a: f64, b: f64) -> f64 {
    a + b
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    binary_scenarios("adddf3", op, &rows())
}

/// `a, b` from the `f64class` draw; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    binary_fuzz("adddf3", op, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    vec![
        ("vec_01", 3.5, 2.0, Some(0x4016_0000_0000_0000)),
        ("vec_02", -1.5, 0.25, Some(0xBFF4_0000_0000_0000)),
        ("cancel_to_zero", 1.0, -1.0, Some(0)),
        ("nan_operand", QNAN, 1.0, Some(0x7FF8_0000_0000_0000)),
        ("inf_operand", f64::INFINITY, 1.0, Some(0x7FF0_0000_0000_0000)),
        ("vec_06", f64::INFINITY, f64::NEG_INFINITY, Some(0x7FF8_0000_0000_0000)),
        ("vec_07", 0.0, -0.0, Some(0)),
        ("vec_08", -0.0, -0.0, Some(0x8000_0000_0000_0000)),
        ("vec_09", MIN_SUB, MIN_SUB, Some(2)),
        ("vec_10", 0.1, 0.2, Some(0x3FD3_3333_3333_3334)),
        ("overflow_inf", f64::MAX, f64::MAX, Some(0x7FF0_0000_0000_0000)),
        ("normal", std::f64::consts::PI, std::f64::consts::E, None),
        ("normal_tie_even", f(0x3FF0_0000_0000_0001), f(0x3CA0_0000_0000_0000), Some(0x3FF0_0000_0000_0002)),
        ("subnormal_operand", MAX_SUB, MIN_SUB, Some(0x0010_0000_0000_0000)),
        ("subnormal_result", f(0x0018_0000_0000_0000), -f64::MIN_POSITIVE, Some(0x0008_0000_0000_0000)),
        ("underflow_zero", MIN_SUB, -MIN_SUB, Some(0)),
        ("snan_operand", SNAN, 1.0, Some(0x7FF8_0000_0000_0000)),
        ("zero_operand", 2.5, 0.0, Some(0x4004_0000_0000_0000)),
        // The longest path measured (review of the Lean spec): two subnormals of opposite
        // signs, exact difference.
        ("worst_cu", f(0x4), f(0x8000_0000_0000_0002), Some(2)),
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
                "normal_tie_even",
                "subnormal_operand",
                "subnormal_result",
                "overflow_inf",
                "underflow_zero",
                "nan_operand",
                "snan_operand",
                "inf_operand",
                "zero_operand",
                "worst_cu",
                "cancel_to_zero",
            ],
        );
    }

    /// `normal_tie_even` is an exact half-ulp tie: the unrounded sum has 54+
    /// significant bits and the excess is exactly `100…0`.
    #[test]
    fn tie_is_exact() {
        let (_, a, b, _) = rows()
            .into_iter()
            .find(|r| r.0 == "normal_tie_even")
            .unwrap();
        check::assert_tie(check::exact_sum(a, b));
    }
}
