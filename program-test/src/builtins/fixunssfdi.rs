//! `__fixunssfdi`: f32 to u64 (`x as u64`, and `u8`..`u32` through it),
//! truncating toward zero.
//!
//! Payload: `[a][expected: u64]`, one slot each; `a` is the argument register
//! (the f32 bits in the low half, see [`crate::host::f32class`]), `expected`
//! the host's `low(a) as u64` with Rust's saturating semantics (NaN and
//! negative give 0, `2^64` and above give `u64::MAX`), compared exactly. As
//! for `__fixunsdfdi`, pinning the saturation is deliberate: Rust's `as`
//! guards the call with `__gesf2`/`__gtsf2` and ignores the libcall's result
//! out of range, but a direct caller of the symbol may rely on it. `run` calls
//! the symbol through a black-boxed function pointer that takes the register
//! as `u64`, so the high half reaches the builtin as the payload has it.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __fixunssfdi(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(__fixunssfdi);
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
    let payload: Vec<u8> = [a, low(a) as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("fixunssfdi", MODE_EXACT, &payload)
}

/// `(scenario name, a register, known result)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u64)> {
    let c = |x: f32| reg(x, 0);
    vec![
        ("zero", c(0.0), 0),
        ("neg_zero", c(-0.0), 0),
        ("min_sub", c(MIN_SUB), 0),
        ("below_one", c(f(0x3F7F_FFFF)), 0),
        // `1.0` takes the conversion path (the longest).
        ("one", c(1.0), 1),
        ("frac", c(2.75), 2),
        ("normal", c(255.75), 255),
        ("exact_2p23", c(8388608.0), 8388608),
        ("exact_2p63", c(9223372036854775808.0), 1 << 63),
        ("max_below_2p64", c(f(0x5F7F_FFFF)), 0xFFFF_FF00_0000_0000),
        ("ge_2p64_saturate", c(f(0x5F80_0000)), u64::MAX),
        ("max", c(f32::MAX), u64::MAX),
        ("inf", c(f32::INFINITY), u64::MAX),
        ("negative", c(-1.0), 0),
        ("neg_inf", c(f32::NEG_INFINITY), 0),
        ("nan", c(QNAN), 0),
        ("snan", c(SNAN), 0),
        ("neg_nan", c(f(0xFFC0_0000)), 0),
        // The high half is ignored.
        ("dirty_hi", reg(255.75, 0xDEAD_BEEF), 255),
        ("dirty_hi_neg", reg(-1.0, 0xFFFF_FFFF), 0),
        ("dirty_hi_big", reg(f(0x5F7F_FFFF), 0xFFFF_FFFF), 0xFFFF_FF00_0000_0000),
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
            assert_eq!(low(a) as u64, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
