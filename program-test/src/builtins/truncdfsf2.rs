//! `__truncdfsf2`: f64 to f32 (`x as f32`), round to nearest, ties to even.
//!
//! Payload: `[a: f64][expected: u64]`, one slot each; `expected` is the
//! host's `a as f32`, zero-extended, compared with the whole of `r0` (any
//! NaN in the low half, with a zero high half, for a NaN): LLVM's callers
//! take the result as zero-extended, so the high half must be zero. `run`
//! calls the `__truncdfsf2` symbol directly through a black-boxed function
//! pointer that returns the register as `u64`.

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
    fn __truncdfsf2(a: f64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.f64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(f64) -> u64 = core::hint::black_box(__truncdfsf2);
    measure(
        mode,
        r,
        a,
        move |a| Reg32(unsafe { conv(a) }),
        Reg32(expected),
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f64class::{self, f},
        rng::Rng,
        Scenario,
    },
    wire::{MODE_EXACT, MODE_NAN},
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: f64) -> Vec<u8> {
    let expected = a as f32;
    let mode = if expected.is_nan() {
        MODE_NAN
    } else {
        MODE_EXACT
    };
    let payload: Vec<u8> = [a.to_bits(), expected.to_bits() as u64]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("truncdfsf2", mode, &payload)
}

/// `(scenario name, a, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, f64, u32)> {
    vec![
        ("zero", 0.0, 0),
        ("neg_zero", -0.0, 0x8000_0000),
        ("one", 1.0, 0x3F80_0000),
        ("tenth", 0.1, 0x3DCC_CCCD),
        ("neg", -2.5, 0xC020_0000),
        // `1 + 2^-24` is a tie (to even, `1`); `1 + 3 · 2^-24` rounds up.
        ("tie_even", f(0x3FF0_0000_1000_0000), 0x3F80_0000),
        ("tie_odd", f(0x3FF0_0000_3000_0000), 0x3F80_0002),
        ("above_tie", f(0x3FF0_0000_1000_0001), 0x3F80_0001),
        // `f32::MAX`, the last value that rounds to it, and the first that overflows.
        ("max", f32::MAX as f64, 0x7F7F_FFFF),
        ("below_overflow", f(0x47EF_FFFF_EFFF_FFFF), 0x7F7F_FFFF),
        ("overflow_tie", f(0x47EF_FFFF_F000_0000), 0x7F80_0000),
        ("overflow", f64::MAX, 0x7F80_0000),
        ("neg_overflow", -1e39, 0xFF80_0000),
        ("inf", f64::INFINITY, 0x7F80_0000),
        ("neg_inf", f64::NEG_INFINITY, 0xFF80_0000),
        ("nan", f64::NAN, 0x7FC0_0000),
        ("snan", f(0x7FF0_0000_0000_0001), 0x7FC0_0000),
        ("neg_nan", f(0xFFF8_0000_0000_0000), 0xFFC0_0000),
        // `MIN_POSITIVE`, a carry into it, subnormal results and their ties.
        ("min_normal", f32::MIN_POSITIVE as f64, 0x0080_0000),
        ("carry_min_normal", f(0x380F_FFFF_F000_0000), 0x0080_0000),
        ("max_sub", f(0x380F_FFFF_C000_0000), 0x007F_FFFF),
        ("sub_tie_even", f(0x36A8_0000_0000_0000), 0x0000_0002),
        ("sub_tie_odd", f(0x36B4_0000_0000_0000), 0x0000_0002),
        ("sub_round_up", f(0x36A8_0000_0000_0001), 0x0000_0002),
        ("min_sub", f(0x36A0_0000_0000_0000), 0x0000_0001),
        // `2^-150` is a tie to `+0`; just above it rounds to `MIN_SUB`.
        ("half_min_sub", f(0x3690_0000_0000_0000), 0),
        ("above_half_min_sub", f(0x3690_0000_0000_0001), 1),
        ("neg_above_half_min_sub", f(0xB690_0000_0000_0001), 0x8000_0001),
        ("below_half_min_sub", f(0x368F_FFFF_FFFF_FFFF), 0),
        ("tiny", f(1), 0),
        ("neg_tiny", f(0x8000_0000_0000_0001), 0x8000_0000),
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

/// Half from the `f64class` draw, half near f32's rounding points: an `f64`
/// with an exponent in or near f32's range (subnormal results and overflow
/// included) whose 29 dropped bits are a midpoint, one off it, zero or random.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    if rng.bool() {
        return data(f64class::draw(rng));
    }
    let e = 1023 - 160 + rng.below(300);
    let hi = rng.next_u64() & ((1 << 23) - 1);
    let lo = match rng.below(6) {
        0 => 1 << 28,
        1 => (1 << 28) + 1,
        2 => (1 << 28) - 1,
        3 => 0,
        4 => rng.next_u64() & ((1 << 29) - 1),
        _ => 1 << rng.below(29),
    };
    let sign = rng.next_u64() & (1 << 63);
    data(f(sign | e << 52 | hi << 29 | lo))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        for (name, a, known) in rows() {
            let got = (a as f32).to_bits();
            let known_nan = f32::from_bits(known).is_nan();
            assert!(
                got == known || (known_nan && f32::from_bits(got).is_nan()),
                "{name}: host {got:#x}, known {known:#x}"
            );
        }
    }
}
