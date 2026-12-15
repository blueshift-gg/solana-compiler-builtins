//! `__floatunsisf`: u32 to f32 (`x as f32`, and `u8`, `u16` through it),
//! round to nearest, ties to even.
//!
//! Payload: `[a][expected: u64]`, one slot each; `a` is the argument register,
//! the u32 in its low half and whatever the caller left in the high half
//! (codegen's callers zero-extend, a Rust call through `extern "C" fn(u32)`
//! need not; the builtin ignores it), `expected` the host's `a as u32 as f32`,
//! zero-extended, compared with the whole of `r0`. `run` calls the symbol
//! through a black-boxed function pointer over `u64` registers.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatunsisf(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(__floatunsisf);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{encode, f32class::draw_round_u64, rng::Rng, Scenario},
    wire::MODE_EXACT,
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let payload: Vec<u8> = [a, (a as u32 as f32).to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("floatunsisf", MODE_EXACT, &payload)
}

/// `(scenario name, a register, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u32)> {
    let hi = |x: u32, h: u32| (h as u64) << 32 | x as u64;
    vec![
        ("zero", 0, 0),
        // `1` takes every normalization step: the worst case.
        ("one", 1, 0x3F80_0000),
        ("small", 3, 0x4040_0000),
        ("exact_2p24", 1 << 24, 0x4B80_0000),
        ("tie_even", (1 << 24) + 1, 0x4B80_0000),
        ("tie_odd", (1 << 24) + 3, 0x4B80_0002),
        ("above_tie", (1 << 25) + 3, 0x4C00_0001),
        ("exact_2p31", 1 << 31, 0x4F00_0000),
        ("tie_2p31", (1 << 31) + (1 << 7), 0x4F00_0000),
        ("tie_odd_2p31", (1 << 31) + (3 << 7), 0x4F00_0002),
        ("max", u32::MAX as u64, 0x4F80_0000),
        // The high half is ignored.
        ("dirty_hi", hi(3, 0xDEAD_BEEF), 0x4040_0000),
        ("dirty_hi_zero", hi(0, 0xFFFF_FFFF), 0),
        ("dirty_hi_max", hi(u32::MAX, 0x8000_0000), 0x4F80_0000),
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

/// A random u32 or one near f32's rounding points, with random high bits one
/// time in two; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let x = if rng.bool() {
        rng.next_u64() as u32
    } else {
        draw_round_u64(rng, 32) as u32
    };
    let hi = if rng.bool() { rng.next_u64() << 32 } else { 0 };
    data(hi | x as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!((a as u32 as f32).to_bits(), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
