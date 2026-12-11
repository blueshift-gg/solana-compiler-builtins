//! `fmodf`: the f32 remainder `x - trunc(x / y) * y`, exact, with the sign of
//! `x` (Rust's `%` on `f32`; also `rem_euclid` and `div_euclid`).
//!
//! Payload: `[x][y][expected: u64]`, one slot each; `x` and `y` are argument
//! registers (the f32 bits in the low half, see [`crate::host::f32class`]),
//! `expected` the host's `low(x) % low(y)`, zero-extended, compared with the
//! whole of `r0` (any NaN in the low half, with a zero high half, for a NaN):
//! LLVM's callers take an f32 libcall result as zero-extended. `run` calls
//! the symbol through a black-boxed function pointer that takes and returns
//! the registers as `u64`, so the high halves reach the builtin as the
//! payload has them.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

/// The result register: compared exactly, or (`MODE_NAN`) a NaN in the low
/// half with a zero high half.
#[cfg(target_arch = "bpf")]
#[derive(PartialEq)]
struct Reg32(u64);

#[cfg(target_arch = "bpf")]
impl super::Checked for Reg32 {
    fn is_nan(&self) -> bool {
        self.0 >> 32 == 0 && self.0 & 0x7FFF_FFFF > 0x7F80_0000
    }
}

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fmodf(x: u64, y: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(x), Some(y), Some(expected)) = (r.u64(), r.u64(), r.u64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(u64, u64) -> u64 = core::hint::black_box(fmodf);
    measure(
        mode,
        r,
        (x, y),
        move |(x, y)| Reg32(unsafe { op(x, y) }),
        Reg32(expected),
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f32class::{draw, f, low, reg, slot, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::{MODE_EXACT, MODE_NAN},
};

/// The host's `x % y` (C's `fmodf`).
#[cfg(not(target_arch = "bpf"))]
pub fn reference(x: f32, y: f32) -> f32 {
    x % y
}

#[cfg(not(target_arch = "bpf"))]
fn data(x: u64, y: u64) -> Vec<u8> {
    let expected = reference(low(x), low(y));
    let mode = if expected.is_nan() {
        MODE_NAN
    } else {
        MODE_EXACT
    };
    let payload: Vec<u8> = [x, y, expected.to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("fmodf", mode, &payload)
}

/// `(scenario name, x register, y register, known result bits)`; `None`
/// takes the host's result as the answer.
#[cfg(not(target_arch = "bpf"))]
type Row = (&'static str, u64, u64, Option<u32>);

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<Row> {
    let c = |x: f32| reg(x, 0);
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    vec![
        ("int", c(7.0), c(3.0), Some(0x3F80_0000)),
        ("neg_x", c(-7.0), c(3.0), Some(0xBF80_0000)),
        ("neg_y", c(7.0), c(-3.0), Some(0x3F80_0000)),
        ("frac", c(5.5), c(1.25), Some(0x3F00_0000)),
        ("exact_zero", c(6.0), c(3.0), Some(0)),
        ("neg_exact_zero", c(-6.0), c(3.0), Some(0x8000_0000)),
        ("equal", c(2.5), c(2.5), Some(0)),
        ("x_smaller", c(1.5), c(2.0), Some(0x3FC0_0000)),
        ("neg_x_smaller", c(-1.5), c(2.0), Some(0xBFC0_0000)),
        ("zero", c(0.0), c(1.0), Some(0)),
        ("neg_zero", c(-0.0), c(1.0), Some(0x8000_0000)),
        ("zero_inf", c(-0.0), c(inf), Some(0x8000_0000)),
        ("y_inf", c(1.5), c(inf), Some(0x3FC0_0000)),
        ("y_neg_inf", c(-1e30), c(ninf), Some((-1e30f32).to_bits())),
        ("pi_mod_1", c(std::f32::consts::PI), c(1.0), None),
        ("tau", c(100.0), c(std::f32::consts::TAU), None),
        ("big_mod_pi", c(1e38), c(std::f32::consts::PI), None),
        ("big_mod_1", c(1e38), c(1.0), Some(0)),
        ("min_sub", c(MIN_SUB), c(MIN_SUB), Some(0)),
        ("sub_sub", c(MAX_SUB), c(f(3)), None),
        ("normal_sub", c(1.0), c(f(3)), None),
        ("sub_result", c(f(0x0080_0001)), c(f(0x0080_0000)), Some(1)),
        ("normal_result", c(f(0x7F7F_FFFF)), c(f(0x7F00_0001)), None),
        ("max_min_sub", c(f32::MAX), c(MIN_SUB), Some(0)),
        ("max_max_sub", c(f32::MAX), c(MAX_SUB), None),
        ("x_inf", c(inf), c(1.0), Some(0x7FC0_0000)),
        ("x_neg_inf", c(ninf), c(inf), Some(0x7FC0_0000)),
        ("y_zero", c(1.0), c(0.0), Some(0x7FC0_0000)),
        ("y_neg_zero", c(1.0), c(-0.0), Some(0x7FC0_0000)),
        ("zero_zero", c(0.0), c(0.0), Some(0x7FC0_0000)),
        ("nan", c(QNAN), c(1.0), Some(0x7FC0_0000)),
        ("nan_right", c(1.0), c(QNAN), Some(0x7FC0_0000)),
        ("snan", c(SNAN), c(1.0), Some(0x7FC0_0000)),
        ("snan_right", c(inf), c(SNAN), Some(0x7FC0_0000)),
        ("neg_nan_right", c(0.0), c(f(0xFFC0_0000)), Some(0x7FC0_0000)),
        // The high halves are ignored.
        ("dirty_hi", reg(7.0, 0xDEAD_BEEF), reg(3.0, 0xFFFF_FFFF), Some(0x3F80_0000)),
        ("dirty_hi_smaller", reg(-1.5, 0x1234_5678), reg(2.0, 0x8000_0000), Some(0xBFC0_0000)),
        // The costliest input (the bound's maximum, 88): exponent difference 253 (six
        // steps of 40 bits) by the largest subnormal, a remainder in [2^8, 2^9) (four
        // halving steps) and a subnormal result.
        ("worst_cu", c(f(0x7F00_0100)), c(f(0x007F_FFFF)), None),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, x, y, _)| Scenario {
            name,
            data: data(x, y),
        })
        .collect()
}

/// A finite nonzero `f32` with a random sign, biased exponent `e` (0 for a
/// subnormal) and random fraction (nonzero if `e = 0`).
#[cfg(not(target_arch = "bpf"))]
fn finite(rng: &mut Rng, e: u32) -> f32 {
    let frac = match rng.below(4) {
        0 => 0,
        1 => 1 << rng.below(23),
        _ => rng.next_u64() as u32 & ((1 << 23) - 1),
    };
    let frac = if e == 0 && frac == 0 { 1 } else { frac };
    let sign = if rng.bool() { 1 << 31 } else { 0 };
    f(sign | e << 23 | frac)
}

/// Half of the draws are a pair of finite values with independent exponents
/// over the whole range, the other half two class draws; random high halves
/// one time in two.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (x, y) = if rng.bool() {
        let ey = rng.below(255) as u32;
        let ex = if rng.bool() {
            rng.below(255) as u32
        } else {
            ey + rng.below(u64::from(255 - ey)) as u32
        };
        (finite(rng, ex), finite(rng, ey))
    } else {
        (draw(rng), draw(rng))
    };
    let x = slot(rng, x);
    let y = slot(rng, y);
    data(x, y)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, x, y, known) in &rows {
            let got = reference(low(x), low(y));
            if let Some(k) = known {
                let k = f(k);
                assert!(
                    got.to_bits() == k.to_bits() || (got.is_nan() && k.is_nan()),
                    "{name}: {got} vs {k}"
                );
            }
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
