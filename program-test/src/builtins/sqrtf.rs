//! `sqrtf`: f32 square root, correctly rounded.
//!
//! Payload: `[a][expected: u64]`, one slot each; `a` is the argument register
//! (the f32 bits in the low half, see [`crate::host::f32class`]) and
//! `expected` is [`reference`] of its low half, zero-extended, compared with
//! the whole of `r0` (`MODE_EXACT`): the host's `f32::sqrt`, except where it
//! is a NaN: a NaN input comes back quieted (its payload kept), any other
//! negative input gives `f32::NAN`. `run` calls the `sqrtf` symbol directly
//! through a black-boxed function pointer that takes and returns the
//! registers as `u64`.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn sqrtf(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(sqrtf);
    measure(mode, r, a, move |a| unsafe { op(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f32class::{draw, f, low, reg, slot, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// The builtin's result: the host's square root (correctly rounded on every
/// IEEE host), a NaN input quieted, `f32::NAN` for any other negative input.
#[cfg(not(target_arch = "bpf"))]
pub fn reference(a: f32) -> f32 {
    if a.is_nan() {
        f(a.to_bits() | 1 << 22)
    } else if a < 0.0 {
        f32::NAN
    } else {
        a.sqrt()
    }
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let expected = reference(low(a)).to_bits() as u64;
    let payload: Vec<u8> = [a, expected].iter().flat_map(|v| v.to_le_bytes()).collect();
    encode("sqrtf", MODE_EXACT, &payload)
}

/// `(scenario name, a register)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64)> {
    let c = |x: f32| reg(x, 0);
    vec![
        ("pos_zero", c(0.0)),
        ("neg_zero", c(-0.0)),
        ("one", c(1.0)),
        ("two", c(2.0)),
        ("four", c(4.0)),
        ("quarter", c(0.25)),
        ("normal", c(std::f32::consts::PI)),
        ("exact_square", c(16769025.0)),
        ("below_four", c(f(0x407F_FFFF))),
        ("below_one", c(f(0x3F7F_FFFF))),
        ("max", c(f32::MAX)),
        ("min_normal", c(f32::MIN_POSITIVE)),
        ("min_sub", c(MIN_SUB)),
        ("max_sub", c(MAX_SUB)),
        ("sub_mid", c(f(0x0000_1234))),
        ("inf", c(f32::INFINITY)),
        ("neg_inf", c(f32::NEG_INFINITY)),
        ("neg_one", c(-1.0)),
        ("neg_sub", c(-MIN_SUB)),
        ("nan", c(QNAN)),
        ("snan", c(SNAN)),
        ("neg_nan", c(f(0xFFC0_0001))),
        // The costliest input: a subnormal of 2 significant bits (three steps
        // of the normalization) whose root needs no correction (60 CUs in the
        // builtin, proved tight).
        ("worst_cu", c(f(0x0000_0002))),
        // The high half is ignored.
        ("dirty_hi", reg(2.0, 0xDEAD_BEEF)),
        ("dirty_hi_sub", reg(MIN_SUB, 0xFFFF_FFFF)),
        ("dirty_hi_neg", reg(-1.0, 0xFFFF_FFFF)),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a)| Scenario {
            name,
            data: data(a),
        })
        .collect()
}

/// `a` from the `f32class` draw half of the time, otherwise any positive
/// bit pattern; random high half one time in two.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = if rng.bool() {
        draw(rng)
    } else {
        f(rng.next_u64() as u32 & 0x7FFF_FFFF)
    };
    let a = slot(rng, a);
    data(a)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        assert_eq!(reference(4.0).to_bits(), 0x4000_0000);
        assert_eq!(reference(-0.0).to_bits(), 0x8000_0000);
        assert_eq!(reference(-1.0).to_bits(), 0x7FC0_0000);
        assert_eq!(reference(SNAN).to_bits(), 0x7FC0_0001);
        assert_eq!(reference(MIN_SUB).to_bits(), 0x1A35_04F3);
        assert_eq!(reference(QNAN).to_bits(), 0x7FC0_0000);
    }
}
