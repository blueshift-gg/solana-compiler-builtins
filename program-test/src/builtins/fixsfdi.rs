//! `__fixsfdi`: f32 to i64 (`x as i64`, and `i8`..`i32` through it),
//! truncating toward zero.
//!
//! Payload: `[a][expected: i64]`, one slot each; `a` is the argument register
//! (the f32 bits in the low half, see [`crate::host::f32class`]), `expected`
//! the host's `low(a) as i64` with Rust's saturating semantics (NaN gives 0,
//! magnitudes from `2^63` give `i64::MAX` or `i64::MIN`), compared exactly.
//! Rust's `as` guards the call with `__gesf2`/`__gtsf2`/`__unordsf2`, but a
//! direct caller of the symbol may rely on the saturation. `run` calls the
//! symbol through a black-boxed function pointer that takes the register as
//! `u64`, so the high half reaches the builtin as the payload has it.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __fixsfdi(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(__fixsfdi);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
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
    let payload: Vec<u8> = [a, low(a) as i64 as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("fixsfdi", MODE_EXACT, &payload)
}

/// `(scenario name, a register, known result)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, i64)> {
    let c = |x: f32| reg(x, 0);
    vec![
        ("zero", c(0.0), 0),
        ("neg_zero", c(-0.0), 0),
        ("min_sub", c(-MIN_SUB), 0),
        ("below_one", c(f(0xBF7F_FFFF)), 0),
        ("one", c(1.0), 1),
        // A negative value in range takes the conversion path and the
        // negation (the longest).
        ("neg_one", c(-1.0), -1),
        ("frac", c(2.75), 2),
        ("neg_frac", c(-2.75), -2),
        ("normal", c(-255.75), -255),
        ("max_below_2p63", c(f(0x5EFF_FFFF)), 0x7FFF_FF80_0000_0000),
        ("neg_max_below_2p63", c(f(0xDEFF_FFFF)), -0x7FFF_FF80_0000_0000),
        ("exact_neg_2p63", c(-9223372036854775808.0), i64::MIN),
        ("ge_2p63_saturate", c(9223372036854775808.0), i64::MAX),
        ("max", c(f32::MAX), i64::MAX),
        ("min", c(f32::MIN), i64::MIN),
        ("inf", c(f32::INFINITY), i64::MAX),
        ("neg_inf", c(f32::NEG_INFINITY), i64::MIN),
        ("nan", c(QNAN), 0),
        ("snan", c(SNAN), 0),
        ("neg_nan", c(f(0xFFC0_0000)), 0),
        // The high half is ignored.
        ("dirty_hi", reg(-255.75, 0xDEAD_BEEF), -255),
        ("dirty_hi_pos", reg(255.75, 0xFFFF_FFFF), 255),
        ("dirty_hi_sat", reg(f32::NEG_INFINITY, 0x1234_5678), i64::MIN),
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

/// `a` from the `f32class` draw, random high half one time in two; the
/// expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    data(slot(rng, a))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!(low(a) as i64, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
