//! `__fixdfdi`: f64 to i64, truncating toward zero.
//!
//! Payload: `[a: f64][expected: i64]`, one slot each. The expected result is
//! the host's `a as i64` with Rust's saturating semantics (NaN gives 0,
//! `-2^63` and below give `i64::MIN`, `2^63` and above give `i64::MAX`),
//! compared exactly.
//!
//! As for `__fixunsdfdi`, pinning Rust's `as i64` is stronger than the libgcc
//! contract (out-of-range and NaN inputs undefined). Rust's own `as i64`
//! guards the call with `__gedf2`, `__gtdf2` and `__unorddf2` and discards
//! the result there, but `to_int_unchecked` and direct callers do not.
//!
//! `run` calls the `__fixdfdi` symbol directly through a black-boxed function
//! pointer, so the cast's own instructions stay out of the timed window.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __fixdfdi(a: f64) -> i64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.f64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(f64) -> i64 = core::hint::black_box(__fixdfdi);
    measure(mode, r, a, move |a| unsafe { conv(a) } as u64, expected)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f64class::{draw, f, MIN_SUB, QNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// `(scenario name, a, known result)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, f64, i64)> {
    vec![
        ("zero", 0.0, 0),
        ("neg_zero", -0.0, 0),
        ("below_one", 0.5, 0),
        ("neg_below_one", -0.9999999, 0),
        ("min_sub", MIN_SUB, 0),
        ("one", 1.0, 1),
        ("neg_one", -1.0, -1),
        ("normal", 255.75, 255),
        ("negative", -255.75, -255),
        ("exact_2p52", 4503599627370496.5, 4503599627370496),
        ("exact_2p53", 9007199254740992.0, 9007199254740992),
        ("below_2p63", f(0x43DF_FFFF_FFFF_FFFF), 9223372036854774784),
        ("neg_below_2p63", f(0xC3DF_FFFF_FFFF_FFFF), -9223372036854774784),
        ("exact_2p63_saturate", 9223372036854775808.0, i64::MAX),
        ("neg_2p63", -9223372036854775808.0, i64::MIN),
        ("neg_above_2p63", f(0xC3E0_0000_0000_0001), i64::MIN),
        ("max", f64::MAX, i64::MAX),
        ("neg_max", f64::MIN, i64::MIN),
        ("inf", f64::INFINITY, i64::MAX),
        ("neg_inf", f64::NEG_INFINITY, i64::MIN),
        ("nan", QNAN, 0),
        ("neg_nan", f(0xFFF8_0000_0000_0000), 0),
        ("snan", f(0x7FF0_0000_0000_0001), 0),
    ]
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: f64) -> Vec<u8> {
    let mut payload = a.to_bits().to_le_bytes().to_vec();
    payload.extend_from_slice(&(a as i64).to_le_bytes());
    encode("fixdfdi", MODE_EXACT, &payload)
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

/// `a` from the `f64class` draw; the expected result is the host's `a as i64`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    data(draw(rng))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!(a as i64, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
