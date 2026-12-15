//! `__floatdisf`: i64 to f32 (`x as f32`), round to nearest, ties to even.
//!
//! Payload: `[a: i64][expected: u64]`, one slot each; `expected` is the
//! host's `a as f32`, zero-extended, compared with the whole of `r0` (the
//! high half must be zero, see `floatundisf`). `run` calls the symbol through
//! a black-boxed function pointer that returns the register as `u64`.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatdisf(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(__floatdisf);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{draw_u64, encode, f32class::draw_round_u64, rng::Rng, Scenario},
    wire::MODE_EXACT,
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: i64) -> Vec<u8> {
    let payload: Vec<u8> = [a as u64, (a as f32).to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("floatdisf", MODE_EXACT, &payload)
}

/// `(scenario name, a, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, i64, u32)> {
    vec![
        ("zero", 0, 0),
        ("one", 1, 0x3F80_0000),
        // `-1` takes the negation and every step of the lower search.
        ("neg_one", -1, 0xBF80_0000),
        ("small", 3, 0x4040_0000),
        ("neg_small", -3, 0xC040_0000),
        ("tie_even", (1 << 24) + 1, 0x4B80_0000),
        ("neg_tie_odd", -((1 << 24) + 3), 0xCB80_0002),
        // `-2^31` takes the negation and every step of the upper search: the
        // worst case.
        ("i32_min", i32::MIN as i64, 0xCF00_0000),
        ("max", i64::MAX, 0x5F00_0000),
        ("neg_max", -i64::MAX, 0xDF00_0000),
        // `|i64::MIN| = 2^63` takes the halving path.
        ("min", i64::MIN, 0xDF00_0000),
        ("neg_tie_far", -((1 << 62) + (1 << 38)), 0xDE80_0000),
        ("neg_sticky_far", -((1 << 62) + (1 << 38) + 1), 0xDE80_0001),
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

/// Half from `draw_u64`, half near f32's rounding points with a random sign;
/// the expected result is the host's `a as f32`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    if rng.bool() {
        data(draw_u64(rng) as i64)
    } else {
        let a = draw_round_u64(rng, 63) as i64;
        data(if rng.bool() { a.wrapping_neg() } else { a })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!((a as f32).to_bits(), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
