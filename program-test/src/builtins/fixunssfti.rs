//! `__fixunssfti`: f32 to u128 (`x as u128`), truncating toward zero.
//!
//! Payload: `[a][expected: u128]`, one slot for `a`, two for the result (low
//! half first); `a` is the argument register (the f32 bits in the low half,
//! see [`crate::host::f32class`]), `expected` the host's `low(a) as u128` with
//! Rust's saturating semantics (NaN and negative give 0, `+∞` gives `u128::MAX`), compared exactly. Rust's `as` guards
//! the call with `__gesf2`/`__gtsf2` and discards an out-of-range result, but a direct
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
    fn __fixunssfti(a: u64) -> u128;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u128()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> u128 = core::hint::black_box(__fixunssfti);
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
    payload.extend_from_slice(&(low(a) as u128).to_le_bytes());
    encode("fixunssfti", MODE_EXACT, &payload)
}

/// `(scenario name, a register, known result)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u128)> {
    let c = |x: f32| reg(x, 0);
    vec![
        ("zero", c(0.0), 0),
        ("neg_zero", c(-0.0), 0),
        ("min_sub", c(MIN_SUB), 0),
        ("below_one", c(f(0x3F7F_FFFF)), 0),
        ("one", c(1.0), 1),
        ("frac", c(2.75), 2),
        ("normal", c(255.75), 255),
        ("max_below_2p64", c(f(0x5F7F_FFFF)), 0xFFFF_FF00_0000_0000),
        ("exact_2p64", c(18446744073709551616.0), 1 << 64),
        ("both_halves", c(f(0x5F80_0001)), (1 << 64) + (1 << 41)),
        ("max", c(f32::MAX), 0xFFFF_FF00_0000_0000 << 64),
        ("inf", c(f32::INFINITY), u128::MAX),
        ("negative", c(-1.0), 0),
        ("neg_big", c(-1e30), 0),
        ("neg_inf", c(f32::NEG_INFINITY), 0),
        ("nan", c(QNAN), 0),
        ("snan", c(SNAN), 0),
        ("neg_nan", c(f(0xFFC0_0000)), 0),
        // The high half is ignored.,
        ("dirty_hi", reg(255.75, 0xDEAD_BEEF), 255),
        ("dirty_hi_wide", reg(f(0x5F80_0001), 0xFFFF_FFFF), (1 << 64) + (1 << 41)),
        ("dirty_hi_neg", reg(-2.0, 0x1234_5678), 0),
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
            assert_eq!(low(a) as u128, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
