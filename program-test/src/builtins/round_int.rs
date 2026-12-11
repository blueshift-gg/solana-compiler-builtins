//! Shared pieces of the f64 round-to-integer builtin modules (`floor`, `ceil`,
//! `trunc`, `round`, `rint`); not a builtin itself.
//!
//! Payload: `[a: f64][expected: f64]`, one slot each, compared bit-exactly
//! (`MODE_EXACT`): `-0.0` and `+0.0` differ, and a NaN must come back as the
//! input NaN, bit for bit. The expected result is the host's operation
//! (`f64::floor`, …), except on a NaN input, where it is the input itself:
//! the builtins return a NaN operand unchanged (a signaling NaN is not
//! quieted), which the host's `frintm`-style instructions do not.
//!
//! `run` calls the libm symbol (`floor`, …) directly through a black-boxed
//! function pointer, so the timed window holds exactly one `callx` into the
//! builtin and LTO cannot inline it.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_unary, crate::wire::Reader};

/// Runs the builtin `op` on the payload.
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub fn run(mode: u8, r: &mut Reader, op: unsafe extern "C" fn(f64) -> f64) -> bool {
    let op: unsafe extern "C" fn(f64) -> f64 = core::hint::black_box(op);
    measure_f64_unary(mode, r, move |a| unsafe { op(a) })
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        f64class::{data, draw, f, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// The builtin's contract: the host's `op`, except that a NaN comes back
/// unchanged.
#[cfg(not(target_arch = "bpf"))]
pub fn reference(op: fn(f64) -> f64, a: f64) -> f64 {
    if a.is_nan() {
        a
    } else {
        op(a)
    }
}

/// Scenarios every round-to-integer builtin runs: `(name, a)`. Each module
/// adds its own `worst_cu` (the longest path for that builtin).
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
pub fn common_rows() -> Vec<(&'static str, f64)> {
    vec![
        ("pos_zero", 0.0),
        ("neg_zero", -0.0),
        ("subnormal", MIN_SUB),
        ("neg_subnormal", -MIN_SUB),
        ("below_half", 0.25),
        ("neg_below_half", -0.25),
        ("half", 0.5),
        ("neg_half", -0.5),
        ("above_half", 0.75),
        ("neg_above_half", -0.75),
        ("below_one", f(0x3FEF_FFFF_FFFF_FFFF)),
        ("one", 1.0),
        ("neg_one", -1.0),
        ("one_and_half", 1.5),
        ("neg_one_and_half", -1.5),
        ("two_and_half", 2.5),
        ("neg_two_and_half", -2.5),
        ("normal", std::f64::consts::PI),
        ("neg_normal", -std::f64::consts::PI),
        ("integer", 12345.0),
        ("neg_integer", -12345.0),
        ("carry_binade", f(0x3FFF_FFFF_FFFF_FFFF)),
        ("neg_carry_binade", f(0xBFFF_FFFF_FFFF_FFFF)),
        ("last_fraction", 4503599627370495.5),
        ("neg_last_fraction", -4503599627370495.5),
        ("exact_2p52", 4503599627370496.0),
        ("neg_exact_2p52", -4503599627370496.0),
        ("large", 1e300),
        ("neg_large", -1e300),
        ("inf", f64::INFINITY),
        ("neg_inf", f64::NEG_INFINITY),
        ("nan", QNAN),
        ("neg_nan", f(0xFFF8_0000_0000_0001)),
        ("snan", SNAN),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios(
    name: &'static str,
    op: fn(f64) -> f64,
    worst: &[(&'static str, f64)],
) -> Vec<Scenario> {
    common_rows()
        .into_iter()
        .chain(worst.iter().copied())
        .map(|(scenario, a)| Scenario {
            name: scenario,
            data: data(name, MODE_EXACT, &[a], reference(op, a)),
        })
        .collect()
}

/// A fuzz operand: the `f64class` draw half of the time, else a value near
/// the rounding decisions: a random integer or half-integer of a random
/// binade below `2^53`, nudged by a few ulps, with a random sign.
#[cfg(not(target_arch = "bpf"))]
pub fn draw_operand(rng: &mut Rng) -> f64 {
    if rng.bool() {
        return draw(rng);
    }
    // A biased exponent around the interesting range `[1021, 1076]`.
    let e = 1020 + rng.below(58);
    let frac = match rng.below(4) {
        0 => rng.next_u64() & ((1 << 52) - 1),
        _ => {
            // Only the bits at or above the half-unit bit, so the value is an
            // integer or a half-integer (a tie), then nudged.
            let k = 1075u64.saturating_sub(e).min(53);
            let keep = if k == 0 { 52 } else { 53 - k.min(53) };
            let top = if keep >= 52 {
                rng.next_u64() & ((1 << 52) - 1)
            } else {
                (rng.next_u64() & ((1 << keep) - 1)) << (52 - keep)
            };
            top.wrapping_add([0, 1, u64::MAX][rng.below(3) as usize]) & ((1 << 52) - 1)
        }
    };
    let sign = if rng.bool() { 1u64 << 63 } else { 0 };
    f64::from_bits(sign | (e << 52) | frac)
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(name: &'static str, op: fn(f64) -> f64, rng: &mut Rng) -> Vec<u8> {
    let a = draw_operand(rng);
    data(name, MODE_EXACT, &[a], reference(op, a))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_distinct() {
        let rows = common_rows();
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
