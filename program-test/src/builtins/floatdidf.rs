//! `__floatdidf`: i64 to f64 (round to nearest, ties to even).
//!
//! Payload: `[a: i64][expected: f64]`, one slot each. The expected result is
//! the host's `a as f64`, compared bit-exactly (the result is never a NaN).
//! `run` calls the `__floatdidf` symbol directly through a black-boxed
//! function pointer, so no instructions of the Rust cast land in the timed
//! window.
//!
//! `worst_cu` takes the longest path: a negative input of at least 2^32 whose
//! high word takes every normalization step.

#[cfg(target_arch = "bpf")]
use {
    super::{measure, Bits},
    crate::wire::Reader,
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatdidf(a: i64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.f64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(i64) -> f64 = core::hint::black_box(__floatdidf);
    measure(
        mode,
        r,
        a as i64,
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
fn rows() -> Vec<(&'static str, i64, u64)> {
    vec![
        ("zero", 0, 0),
        ("one", 1, 0x3FF0_0000_0000_0000),
        ("neg_one", -1, 0xBFF0_0000_0000_0000),
        ("small", 3, 0x4008_0000_0000_0000),
        ("neg_small", -3, 0xC008_0000_0000_0000),
        ("exact_2p53", 1 << 53, 0x4340_0000_0000_0000),
        ("round_tie_even", (1 << 53) + 1, 0x4340_0000_0000_0000),
        ("round_up", (1 << 53) + 3, 0x4340_0000_0000_0002),
        ("neg_round_tie_even", -((1 << 53) + 1), 0xC340_0000_0000_0000),
        ("neg_round_up", -((1 << 53) + 3), 0xC340_0000_0000_0002),
        ("round_below_half", (1 << 62) + 0x1FF, 0x43D0_0000_0000_0000),
        ("round_above_half", (1 << 62) + 0x201, 0x43D0_0000_0000_0001),
        ("carry_binade", (1 << 62) - 1, 0x43D0_0000_0000_0000),
        ("max", i64::MAX, 0x43E0_0000_0000_0000),
        ("min", i64::MIN, 0xC3E0_0000_0000_0000),
        ("neg_max", -i64::MAX, 0xC3E0_0000_0000_0000),
        ("u32_max", (1 << 32) - 1, 0x41EF_FFFF_FFE0_0000),
        ("exact_2p32", 1 << 32, 0x41F0_0000_0000_0000),
        ("big_tie_even", (1 << 62) + 0x200, 0x43D0_0000_0000_0000),
        ("big_tie_odd", (1 << 62) + 0x600, 0x43D0_0000_0000_0002),
        ("neg_big_tie_odd", -(i64::MAX - 0x5FF), 0xC3DF_FFFF_FFFF_FFFE),
        ("neg_mid", -((1 << 40) + 3), 0xC270_0000_0000_3000),
        // The costliest path: negative, at least 2^32, and every step of the
        // high word's normalization taken.
        ("worst_cu", -((1 << 32) + 1), 0xC1F0_0000_0010_0000),
    ]
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: i64) -> Vec<u8> {
    let mut payload = a.to_le_bytes().to_vec();
    payload.extend_from_slice(&(a as f64).to_bits().to_le_bytes());
    encode("floatdidf", MODE_EXACT, &payload)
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

/// `draw_u64` as `i64`: raw bits, the edges and powers of two ±{0,1}, of
/// either sign. The expected result is the host's `a as f64`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = draw_u64(rng) as i64;
    data(if rng.below(2) == 0 {
        a
    } else {
        a.wrapping_neg()
    })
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
}
