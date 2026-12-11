//! Shared pieces of the f32 round-to-integer builtin modules (`floorf`,
//! `ceilf`, `truncf`, `roundf`, `rintf`); not a builtin itself.
//!
//! Payload: `[a][expected: u64]`, one slot each; `a` is the argument register
//! (the f32 bits in the low half and whatever the caller left in the high
//! half, see [`crate::host::f32class`]), `expected` the result zero-extended,
//! compared with the whole of `r0` (`MODE_EXACT`): `-0.0` and `+0.0` differ, a
//! NaN must come back as the input NaN, bit for bit, and the high half must
//! be 0. The expected result is the host's operation (`f32::floor`, …) of the
//! low half, except on a NaN, where it is the input itself: the builtins
//! return a NaN operand unchanged (a signaling NaN is not quieted).
//!
//! `run` calls the libm symbol (`floorf`, …) through a black-boxed function
//! pointer over `u64` registers, so the timed window holds exactly one
//! `callx` into the builtin and the high half reaches it as the payload has
//! it.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

/// Runs the builtin `op` on the payload.
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub fn run(mode: u8, r: &mut Reader, op: unsafe extern "C" fn(u64) -> u64) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(op);
    measure(mode, r, a, move |a| unsafe { op(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f32class::{draw, f, low, reg, slot, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// The builtin's contract: the host's `op`, except that a NaN comes back
/// unchanged.
#[cfg(not(target_arch = "bpf"))]
pub fn reference(op: fn(f32) -> f32, a: f32) -> f32 {
    if a.is_nan() {
        a
    } else {
        op(a)
    }
}

#[cfg(not(target_arch = "bpf"))]
fn data(name: &str, op: fn(f32) -> f32, a: u64) -> Vec<u8> {
    let expected = reference(op, low(a)).to_bits() as u64;
    let payload: Vec<u8> = [a, expected].iter().flat_map(|v| v.to_le_bytes()).collect();
    encode(name, MODE_EXACT, &payload)
}

/// Scenarios every f32 round-to-integer builtin runs: `(name, a register)`.
/// Each module adds its own `worst_cu` (the longest path for that builtin).
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
pub fn common_rows() -> Vec<(&'static str, u64)> {
    let c = |x: f32| reg(x, 0);
    vec![
        ("pos_zero", c(0.0)),
        ("neg_zero", c(-0.0)),
        ("subnormal", c(MIN_SUB)),
        ("neg_subnormal", c(-MIN_SUB)),
        ("below_half", c(0.25)),
        ("neg_below_half", c(-0.25)),
        ("half", c(0.5)),
        ("neg_half", c(-0.5)),
        ("above_half", c(0.75)),
        ("neg_above_half", c(-0.75)),
        ("below_one", c(f(0x3F7F_FFFF))),
        ("one", c(1.0)),
        ("neg_one", c(-1.0)),
        ("one_and_half", c(1.5)),
        ("neg_one_and_half", c(-1.5)),
        ("two_and_half", c(2.5)),
        ("neg_two_and_half", c(-2.5)),
        ("normal", c(core::f32::consts::PI)),
        ("neg_normal", c(-core::f32::consts::PI)),
        ("integer", c(12345.0)),
        ("neg_integer", c(-12345.0)),
        ("carry_binade", c(f(0x3FFF_FFFF))),
        ("neg_carry_binade", c(f(0xBFFF_FFFF))),
        ("last_fraction", c(8388607.5)),
        ("neg_last_fraction", c(-8388607.5)),
        ("exact_2p23", c(8388608.0)),
        ("neg_exact_2p23", c(-8388608.0)),
        ("large", c(1e30)),
        ("neg_large", c(-1e30)),
        ("inf", c(f32::INFINITY)),
        ("neg_inf", c(f32::NEG_INFINITY)),
        ("nan", c(QNAN)),
        ("neg_nan", c(f(0xFFC0_0001))),
        ("snan", c(SNAN)),
        // The high half is ignored, and not passed through to the result.
        ("dirty_hi", reg(-2.5, 0xDEAD_BEEF)),
        ("dirty_hi_small", reg(0.75, 0xFFFF_FFFF)),
        ("dirty_hi_nan", reg(SNAN, 0x1234_5678)),
        ("dirty_hi_large", reg(-1e30, 0xFFFF_FFFF)),
        ("dirty_hi_neg_zero", reg(-0.0, 0xFFFF_FFFF)),
        ("dirty_hi_inf", reg(f32::INFINITY, 0x8000_0000)),
        ("dirty_hi_integer", reg(12345.0, 0xFFFF_FFFF)),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios(
    name: &'static str,
    op: fn(f32) -> f32,
    worst: &[(&'static str, f32)],
) -> Vec<Scenario> {
    common_rows()
        .into_iter()
        .chain(worst.iter().map(|&(n, a)| (n, reg(a, 0))))
        .map(|(scenario, a)| Scenario {
            name: scenario,
            data: data(name, op, a),
        })
        .collect()
}

/// A fuzz operand: the `f32class` draw half of the time, else a value near
/// the rounding decisions: a random integer or half-integer of a random
/// binade below `2^24`, nudged by one ulp either way, with a random sign.
#[cfg(not(target_arch = "bpf"))]
pub fn draw_operand(rng: &mut Rng) -> f32 {
    if rng.bool() {
        return draw(rng);
    }
    // A biased exponent around the interesting range `[124, 151]`.
    let e = 123 + rng.below(30) as u32;
    let frac = match rng.below(4) {
        0 => rng.next_u64() as u32 & ((1 << 23) - 1),
        _ => {
            // Only the bits at or above the half-unit bit, so the value is an
            // integer or a half-integer (a tie), then nudged.
            let k = 150u32.saturating_sub(e).min(24);
            let keep = 24 - k;
            let top = if keep >= 23 {
                rng.next_u64() as u32 & ((1 << 23) - 1)
            } else {
                (rng.next_u64() as u32 & ((1 << keep) - 1)) << (23 - keep)
            };
            top.wrapping_add([0, 1, u32::MAX][rng.below(3) as usize]) & ((1 << 23) - 1)
        }
    };
    let sign = if rng.bool() { 1u32 << 31 } else { 0 };
    f32::from_bits(sign | (e << 23) | frac)
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(name: &'static str, op: fn(f32) -> f32, rng: &mut Rng) -> Vec<u8> {
    let a = draw_operand(rng);
    data(name, op, slot(rng, a))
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
