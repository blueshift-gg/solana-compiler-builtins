//! `__floatundidf`: u64 to f64 (round to nearest, ties to even).
//!
//! Payload: `[a: u64][expected: f64]`, one slot each. The expected result is
//! the host's `a as f64`, compared bit-exactly (the result is never a NaN).
//! `run` calls the `__floatundidf` symbol directly through a black-boxed
//! function pointer, so no instructions of the Rust cast land in the timed
//! window and LTO cannot inline the call.
//!
//! `vec_NN` are the vectors of the former `test_floatundidf`, numbered by
//! their position there; a vector that coincides with a named scenario
//! carries its name instead.

#[cfg(target_arch = "bpf")]
use {
    super::{measure, Bits},
    crate::wire::Reader,
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatundidf(a: u64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.f64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> f64 = core::hint::black_box(__floatundidf);
    measure(
        mode,
        r,
        a,
        move |a| Bits(unsafe { conv(a) }.to_bits()),
        Bits(expected.to_bits()),
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{draw_u64, encode, rng::Rng, Scenario},
    wire::MODE_EXACT,
};

/// `(scenario name, a, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u64)> {
    vec![
        ("zero", 0, 0),
        ("vec_02", 1, 0x3FF0_0000_0000_0000),
        ("vec_03", 2, 0x4000_0000_0000_0000),
        ("small", 3, 0x4008_0000_0000_0000),
        ("vec_05", 1 << 52, 0x4330_0000_0000_0000),
        ("vec_06", (1 << 52) + 1, 0x4330_0000_0000_0001),
        ("vec_07", (1 << 53) - 1, 0x433F_FFFF_FFFF_FFFF),
        ("exact_2p53", 1 << 53, 0x4340_0000_0000_0000),
        ("vec_09", 1 << 63, 0x43E0_0000_0000_0000),
        ("round_tie_even", (1 << 53) + 1, 0x4340_0000_0000_0000),
        ("round_up", (1 << 53) + 3, 0x4340_0000_0000_0002),
        ("vec_12", (1 << 54) + 2, 0x4350_0000_0000_0000),
        ("vec_13", (1 << 54) + 6, 0x4350_0000_0000_0002),
        ("vec_14", 0xFFFF_FFFF_FFFF_F800, 0x43EF_FFFF_FFFF_FFFF),
        ("max", u64::MAX, 0x43F0_0000_0000_0000),
    ]
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let mut payload = a.to_le_bytes().to_vec();
    payload.extend_from_slice(&(a as f64).to_bits().to_le_bytes());
    encode("floatundidf", MODE_EXACT, &payload)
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

/// Raw bits or a power of two ±{0,1}; the expected result is the host's `a as f64`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    data(draw_u64(rng))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!((a as f64).to_bits(), known, "{name}");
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
            "zero",
            "small",
            "exact_2p53",
            "round_tie_even",
            "round_up",
            "max",
        ];
        want.sort();
        assert_eq!(have, want);
    }

    /// `round_tie_even` and `round_up` are exact half-ulp ties: in
    /// [2^53, 2^54) the spacing is 2, so an odd input sits halfway between
    /// two representable neighbours.
    #[test]
    fn ties_are_ties() {
        for (name, a, _) in rows() {
            if name == "round_tie_even" || name == "round_up" {
                assert!((1u64 << 53..1 << 54).contains(&a) && a % 2 == 1, "{name}");
            }
        }
    }
}
