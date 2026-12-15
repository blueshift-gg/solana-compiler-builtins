//! `__floatundisf`: u64 to f32 (`x as f32`), round to nearest, ties to even.
//!
//! Payload: `[a: u64][expected: u64]`, one slot each; `expected` is the
//! host's `a as f32`, zero-extended, compared with the whole of `r0`: LLVM's
//! callers take an f32 result as zero-extended, so the high half must be
//! zero. `run` calls the symbol through a black-boxed function pointer that
//! returns the register as `u64`.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatundisf(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(__floatundisf);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{draw_u64, encode, f32class::draw_round_u64, rng::Rng, Scenario},
    wire::MODE_EXACT,
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let payload: Vec<u8> = [a, (a as f32).to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("floatundisf", MODE_EXACT, &payload)
}

/// `(scenario name, a, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u32)> {
    vec![
        ("zero", 0, 0),
        // `1` takes every step of the lower search.
        ("one", 1, 0x3F80_0000),
        ("small", 3, 0x4040_0000),
        ("exact_2p24", 1 << 24, 0x4B80_0000),
        ("exact_2p24_m1", (1 << 24) - 1, 0x4B7F_FFFF),
        ("tie_even", (1 << 24) + 1, 0x4B80_0000),
        ("tie_odd", (1 << 24) + 3, 0x4B80_0002),
        ("above_tie", (1 << 25) + 3, 0x4C00_0001),
        // `2^31` takes every step of the upper search: the worst case.
        ("exact_2p31", 1 << 31, 0x4F00_0000),
        ("u32_max", u32::MAX as u64, 0x4F80_0000),
        ("exact_2p32", 1 << 32, 0x4F80_0000),
        ("sticky_far", (1 << 62) + (1 << 38) + 1, 0x5E80_0001),
        ("tie_far", (1 << 62) + (1 << 38), 0x5E80_0000),
        ("exact_2p63", 1 << 63, 0x5F00_0000),
        // Above `2^63` the halving keeps the dropped bit as sticky.
        ("tie_2p63", (1 << 63) + (1 << 39), 0x5F00_0000),
        ("sticky_2p63", (1 << 63) + (1 << 39) + 1, 0x5F00_0001),
        ("tie_odd_2p63", (1 << 63) + (3 << 39), 0x5F00_0002),
        ("max", u64::MAX, 0x5F80_0000),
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

/// Half from `draw_u64`, half near f32's rounding points; the expected result
/// is the host's `a as f32`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    if rng.bool() {
        data(draw_u64(rng))
    } else {
        data(draw_round_u64(rng, 64))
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
