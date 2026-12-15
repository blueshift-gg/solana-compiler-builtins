//! `__floatsisf`: i32 to f32 (`x as f32`, and `i8`, `i16` through it), round
//! to nearest, ties to even.
//!
//! Payload: `[a][expected: u64]`, one slot each; `a` is the argument register,
//! the i32 in its low half and whatever the caller left in the high half
//! (codegen's callers sign-extend, a Rust call through `extern "C" fn(i32)`
//! zero-extends; the builtin ignores it), `expected` the host's
//! `a as u32 as i32 as f32`, zero-extended, compared with the whole of `r0`.
//! `run` calls the symbol through a black-boxed function pointer over `u64`
//! registers.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatsisf(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(__floatsisf);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{encode, f32class::draw_round_u64, rng::Rng, Scenario},
    wire::MODE_EXACT,
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let payload: Vec<u8> = [a, (a as u32 as i32 as f32).to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("floatsisf", MODE_EXACT, &payload)
}

/// `(scenario name, a register, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u32)> {
    // A codegen caller's register (sign-extended), and one with `h` above.
    let s = |x: i32| x as i64 as u64;
    let hi = |x: i32, h: u32| (h as u64) << 32 | x as u32 as u64;
    vec![
        ("zero", 0, 0),
        // `1` takes every normalization step and the zero test: the worst case.
        ("one", 1, 0x3F80_0000),
        // `-1` takes the negation and every normalization step.
        ("neg_one", s(-1), 0xBF80_0000),
        ("small", 3, 0x4040_0000),
        ("neg_small", s(-3), 0xC040_0000),
        ("tie_even", (1 << 24) + 1, 0x4B80_0000),
        ("neg_tie_odd", s(-((1 << 24) + 3)), 0xCB80_0002),
        ("max", i32::MAX as u64, 0x4F00_0000),
        ("neg_max", s(-i32::MAX), 0xCF00_0000),
        // `|i32::MIN| = 2^31`.
        ("min", s(i32::MIN), 0xCF00_0000),
        // The high half is ignored: zero-extended, or garbage.
        ("zext_neg", hi(-3, 0), 0xC040_0000),
        ("dirty_hi", hi(3, 0xDEAD_BEEF), 0x4040_0000),
        ("dirty_hi_neg", hi(-1, 0x1234_5678), 0xBF80_0000),
        ("dirty_hi_zero", hi(0, 0xFFFF_FFFF), 0),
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

/// A random i32 or one near f32's rounding points with a random sign, in a
/// register sign-extended, zero-extended or with random high bits; the
/// expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let mut x = if rng.bool() {
        rng.next_u64() as i32
    } else {
        draw_round_u64(rng, 31) as i32
    };
    if rng.bool() {
        x = x.wrapping_neg();
    }
    let reg = match rng.below(3) {
        0 => x as i64 as u64,
        1 => x as u32 as u64,
        _ => rng.next_u64() << 32 | x as u32 as u64,
    };
    data(reg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!((a as u32 as i32 as f32).to_bits(), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
