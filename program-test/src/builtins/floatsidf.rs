//! `__floatsidf`: i32 to f64 (exact).
//!
//! Payload: `[a: i64][expected: f64]`, one slot each; `a` is an `i32`
//! sign-extended to 64 bits, as the caller passes it in `r1`. The expected
//! result is the host's `a as f64`, compared bit-exactly.
//! `run` calls the `__floatsidf` symbol directly through a black-boxed
//! function pointer, so no instructions of the Rust cast land in the timed
//! window.
//!
//! `one` takes the longest path (every normalization step, positive).

#[cfg(target_arch = "bpf")]
use {
    super::{measure, Bits},
    crate::wire::Reader,
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatsidf(a: i32) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.f64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(i32) -> f64 = core::hint::black_box(__floatsidf);
    measure(
        mode,
        r,
        a as i32,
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
fn rows() -> Vec<(&'static str, i32, u64)> {
    vec![
        ("zero", 0, 0),
        ("one", 1, 0x3FF0_0000_0000_0000),
        ("neg_one", -1, 0xBFF0_0000_0000_0000),
        ("small", 3, 0x4008_0000_0000_0000),
        ("neg_small", -3, 0xC008_0000_0000_0000),
        ("bit16", 1 << 16, 0x40F0_0000_0000_0000),
        ("odd_mid", 0x0012_3457, 0x4132_3457_0000_0000),
        ("max", i32::MAX, 0x41DF_FFFF_FFC0_0000),
        ("min", i32::MIN, 0xC1E0_0000_0000_0000),
        ("neg_max", -i32::MAX, 0xC1DF_FFFF_FFC0_0000),
    ]
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: i32) -> Vec<u8> {
    let mut payload = (a as i64).to_le_bytes().to_vec();
    payload.extend_from_slice(&(a as f64).to_bits().to_le_bytes());
    encode("floatsidf", MODE_EXACT, &payload)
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

/// The low or high half of a `draw_u64`, as `i32`. The expected result is the
/// host's `a as f64`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let v = draw_u64(rng);
    data(if rng.below(2) == 0 {
        v as i32
    } else {
        (v >> 32) as i32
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
