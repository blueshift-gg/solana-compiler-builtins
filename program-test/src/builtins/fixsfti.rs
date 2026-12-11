//! `__fixsfti`: f32 to i128 (`x as i128`), truncating toward zero.
//!
//! Payload: `[a][expected: i128]`, one slot for `a`, two for the result (low
//! half first); `a` is the argument register (the f32 bits in the low half,
//! see [`crate::host::f32class`]), `expected` the host's `low(a) as i128` with
//! Rust's saturating semantics (NaN gives 0, magnitudes from `2^127` give `i128::MAX` or `i128::MIN`), compared exactly. Rust's `as` guards
//! the call with `__gesf2`/`__gtsf2`/`__unordsf2` and discards an out-of-range result, but a direct
//! caller of the symbol (`to_int_unchecked`, or this harness) may rely on the
//! saturation.
//!
//! `run` calls the symbol through a black-boxed function pointer that takes
//! the register as `u64`, so the high half reaches the builtin as the payload
//! has it. The builtin returns the result in `r0` (low half) and `r2` (high
//! half), as `__udivti3` does.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __fixsfti(a: u64) -> i128;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u128()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> i128 = core::hint::black_box(__fixsfti);
    measure(
        mode,
        r,
        a,
        move |a| unsafe { conv(a) as i128 },
        expected as i128,
    )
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

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let mut payload = a.to_le_bytes().to_vec();
    payload.extend_from_slice(&(low(a) as i128).to_le_bytes());
    encode("fixsfti", MODE_EXACT, &payload)
}

/// `(scenario name, a register, known result)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, i128)> {
    let c = |x: f32| reg(x, 0);
    vec![
        ("zero", c(0.0), 0),
        ("neg_zero", c(-0.0), 0),
        ("min_sub", c(-MIN_SUB), 0),
        ("below_one", c(f(0xBF7F_FFFF)), 0),
        ("one", c(1.0), 1),
        ("neg_one", c(-1.0), -1),
        ("frac", c(2.75), 2),
        ("neg_frac", c(-2.75), -2),
        ("normal", c(-255.75), -255),
        ("max_below_2p64", c(f(0x5F7F_FFFF)), 0xFFFF_FF00_0000_0000),
        ("neg_max_below_2p64", c(f(0xDF7F_FFFF)), -0xFFFF_FF00_0000_0000),
        ("exact_2p64", c(18446744073709551616.0), 1 << 64),
        ("neg_exact_2p64", c(-18446744073709551616.0), -(1 << 64)),
        ("both_halves", c(f(0x5F80_0001)), (1 << 64) + (1 << 41)),
        ("neg_both_halves", c(f(0xDF80_0001)), -((1 << 64) + (1 << 41))),
        ("max_below_2p127", c(f(0x7EFF_FFFF)), 0x7FFF_FF80_0000_0000 << 64),
        ("neg_max_below_2p127", c(f(0xFEFF_FFFF)), -(0x7FFF_FF80_0000_0000 << 64)),
        ("exact_neg_2p127", c(f(0xFF00_0000)), i128::MIN),
        ("ge_2p127_saturate", c(f(0x7F00_0000)), i128::MAX),
        ("max", c(f32::MAX), i128::MAX),
        ("min", c(f32::MIN), i128::MIN),
        ("inf", c(f32::INFINITY), i128::MAX),
        ("neg_inf", c(f32::NEG_INFINITY), i128::MIN),
        ("nan", c(QNAN), 0),
        ("snan", c(SNAN), 0),
        ("neg_nan", c(f(0xFFC0_0000)), 0),
        // The high half is ignored.,
        ("dirty_hi", reg(-255.75, 0xDEAD_BEEF), -255),
        ("dirty_hi_wide", reg(f(0xDF80_0001), 0xFFFF_FFFF), -((1 << 64) + (1 << 41))),
        ("dirty_hi_sat", reg(f32::NEG_INFINITY, 0x1234_5678), i128::MIN),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a, _)| Scenario {
            name,
            data: data(a),
        })
        .collect()
}

/// `a` from the `f32class` draw half of the time; otherwise a random
/// significand and sign with a biased exponent in `124..=255` (`|a|` from
/// `1/8` to `∞` and NaN), which covers both conversion paths and saturation.
/// Random high half one time in two.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = if rng.bool() {
        draw(rng)
    } else {
        let e = 124 + rng.below(132) as u32;
        f((rng.next_u64() as u32 & 0x807F_FFFF) | e << 23)
    };
    data(slot(rng, a))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!(low(a) as i128, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
