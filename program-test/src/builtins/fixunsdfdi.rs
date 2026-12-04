//! `__fixunsdfdi`: f64 to u64, truncating toward zero.
//!
//! Payload: `[a: f64][expected: u64]`, one slot each. The expected result is
//! the host's `a as u64` with Rust's saturating semantics (NaN and negative
//! give 0, 2^64 and above give `u64::MAX`), compared exactly.
//!
//! Pinning Rust's `as u64` semantics is deliberate. It is stronger than the
//! libgcc contract, under which the result for NaN, negative and
//! out-of-range inputs is undefined. Our `__fixunsdfdi` saturates today and
//! callers of the symbol (including this harness, which calls it directly)
//! may rely on that, so these scenarios keep any rewrite saturating.
//!
//! `run` calls the `__fixunsdfdi` symbol directly through a black-boxed
//! function pointer, so the cast's own instructions stay out of the timed
//! window and LTO cannot inline the call.
//!
//! `vec_NN` are the vectors of the former `test_fixunsdfdi`, numbered by
//! their position there; a vector that coincides with a named scenario
//! carries its name instead.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __fixunsdfdi(a: f64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.f64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(f64) -> u64 = core::hint::black_box(__fixunsdfdi);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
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
fn rows() -> Vec<(&'static str, f64, u64)> {
    vec![
        ("vec_01", 0.0, 0),
        ("below_one", 0.5, 0),
        ("vec_03", 1.0, 1),
        ("vec_04", 1.9999999, 1),
        ("vec_05", 2.5, 2),
        ("normal", 255.75, 255),
        ("vec_07", f(0x3FEF_FFFF_FFFF_FFFF), 0),
        ("vec_08", MIN_SUB, 0),
        ("vec_09", 9007199254740992.0, 9007199254740992),
        ("exact_2p63", 9223372036854775808.0, 9223372036854775808),
        ("vec_11", 13835058055282163712.0, 13835058055282163712),
        ("vec_12", f(0x43EF_FFFF_FFFF_FFFF), 18446744073709549568),
        ("ge_2p64_saturate", f(0x43F0_0000_0000_0000), u64::MAX),
        ("vec_14", f64::MAX, u64::MAX),
        ("inf", f64::INFINITY, u64::MAX),
        ("vec_16", -0.0, 0),
        ("negative", -1.0, 0),
        ("vec_18", -1e300, 0),
        ("vec_19", f64::NEG_INFINITY, 0),
        ("nan", QNAN, 0),
        ("vec_21", f(0xFFF8_0000_0000_0000), 0),
    ]
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: f64) -> Vec<u8> {
    let mut payload = a.to_bits().to_le_bytes().to_vec();
    payload.extend_from_slice(&(a as u64).to_le_bytes());
    encode("fixunsdfdi", MODE_EXACT, &payload)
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

/// `a` from the `f64class` draw; the expected result is the host's `a as u64`.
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
            assert_eq!(a as u64, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    #[test]
    fn scenario_names() {
        let mut have: Vec<_> = rows()
            .iter()
            .map(|r| r.0)
            .filter(|n| !n.starts_with("vec_"))
            .collect();
        have.sort();
        let mut want = [
            "below_one",
            "normal",
            "exact_2p63",
            "ge_2p64_saturate",
            "inf",
            "negative",
            "nan",
        ];
        want.sort();
        assert_eq!(have, want);
    }
}
