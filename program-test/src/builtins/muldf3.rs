//! `__muldf3`: f64 multiplication.
//!
//! Payload: `[a: f64][b: f64][expected: f64]`, one slot each. The expected
//! result is the host's own `a * b`; it matches bit-exactly (including the
//! sign of zero) unless it is a NaN, in which case any NaN matches
//! (`MODE_NAN`). `run` applies the Rust operator to black-boxed operands, so
//! LLVM lowers it to the `__muldf3` libcall.
//!
//! `vec_NN` are the vectors of the former `test_muldf3` tests, numbered by
//! their position there; a vector that coincides with a named scenario carries
//! its name instead.
//!
//! `underflow_zero` is itself a half-ulp tie (min subnormal * 0.5 rounds to
//! the even neighbour, 0).
//!
//! Half of the fuzz draws are products on or within a tiny fraction of an
//! ulp of a rounding midpoint (`f64class::near_mul`). Uniformly random
//! operands almost never land there.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_binary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    measure_f64_binary(mode, r, |(a, b)| a * b)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{binary_fuzz_near, binary_scenarios, f, near_mul, Row, MIN_SUB, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
fn op(a: f64, b: f64) -> f64 {
    a * b
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    binary_scenarios("muldf3", op, &rows())
}

/// `a, b` on or near a rounding midpoint half of the time, from the
/// `f64class` draw otherwise; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    binary_fuzz_near("muldf3", op, near_mul, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    vec![
        ("vec_01", 3.5, 2.0, Some(0x401C_0000_0000_0000)),
        ("vec_02", 0.5, 0.5, Some(0x3FD0_0000_0000_0000)),
        ("vec_03", -2.0, 3.0, Some(0xC018_0000_0000_0000)),
        ("nan_operand", QNAN, 2.0, Some(0x7FF8_0000_0000_0000)),
        ("inf_operand", f64::INFINITY, 2.0, Some(0x7FF0_0000_0000_0000)),
        ("vec_06", f64::INFINITY, 0.0, Some(0x7FF8_0000_0000_0000)),
        ("zero_operand", -1.0, 0.0, Some(0x8000_0000_0000_0000)),
        ("vec_08", -1.0, -0.0, Some(0)),
        ("subnormal_operand", f(2), 0.5, Some(1)),
        ("overflow_inf", f64::MAX, 2.0, Some(0x7FF0_0000_0000_0000)),
        ("underflow_zero", MIN_SUB, 0.5, Some(0)),
        ("normal", std::f64::consts::PI, std::f64::consts::E, None),
        ("normal_tie_even", f(0x3FF0_0000_0200_0000), f(0x3FF0_0000_0400_0000), Some(0x3FF0_0000_0600_0000)),
        ("subnormal_result", f(0x0018_0000_0000_0000), 0.5, Some(0x000C_0000_0000_0000)),
        ("snan_operand", SNAN, 2.0, Some(0x7FF8_0000_0000_0000)),
        // The longest path measured (review of the Lean spec): two subnormals, the
        // product underflows to -0.
        ("worst_cu", f(0x0004_4024_03ED_D8B9), f(0x8004_4024_03ED_D8BE), Some(0x8000_0000_0000_0000)),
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
            ],
        );
    }

    /// `normal_tie_even` is an exact half-ulp tie: the unrounded product has
    /// 54+ significant bits and the excess is exactly `100…0`.
    #[test]
    fn tie_is_exact() {
        let (_, a, b, _) = rows()
            .into_iter()
            .find(|r| r.0 == "normal_tie_even")
            .unwrap();
        check::assert_tie(check::exact_product(a, b));
    }
}
