//! `__extendsfdf2`: f32 to f64 (`x as f64`), exact.
//!
//! Payload: `[a][expected: f64]`, one slot each; `a` is the argument register
//! (the f32 bits in the low half, see [`crate::host::f32class`]), `expected`
//! the host's `a as f64`, compared bit-exactly (any NaN for a NaN). `run`
//! calls the `__extendsfdf2` symbol directly through a black-boxed function
//! pointer that takes the register as `u64`, so the high half reaches the
//! builtin as the payload has it.

#[cfg(target_arch = "bpf")]
use {
    super::{measure, Bits},
    crate::wire::Reader,
};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __extendsfdf2(a: u64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u64) -> f64 = core::hint::black_box(__extendsfdf2);
    measure(
        mode,
        r,
        a,
        move |a| Bits(unsafe { conv(a) }.to_bits()),
        Bits(expected),
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    encode,
    f32class::{draw, f, low, reg, slot, MAX_SUB, MIN_SUB, QNAN, SNAN},
    f64class::mode_for,
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let expected = low(a) as f64;
    let payload: Vec<u8> = [a, expected.to_bits()]
        .iter()
        .flat_map(|v| v.to_le_bytes())
        .collect();
    encode("extendsfdf2", mode_for(expected), &payload)
}

/// `(scenario name, a register, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u64, u64)> {
    let c = |x: f32| reg(x, 0);
    vec![
        ("zero", c(0.0), 0),
        ("neg_zero", c(-0.0), 0x8000_0000_0000_0000),
        ("one", c(1.0), 0x3FF0_0000_0000_0000),
        ("normal", c(-1.5), 0xBFF8_0000_0000_0000),
        ("max", c(f32::MAX), 0x47EF_FFFF_E000_0000),
        ("min_normal", c(f32::MIN_POSITIVE), 0x3810_0000_0000_0000),
        ("max_sub", c(MAX_SUB), 0x380F_FFFF_C000_0000),
        ("sub_half", c(f(0x0040_0000)), 0x3800_0000_0000_0000),
        ("sub_mid", c(-f(0x0000_1234)), 0xB762_3400_0000_0000),
        // The smallest subnormal takes every normalization step: the worst case.
        ("min_sub", c(MIN_SUB), 0x36A0_0000_0000_0000),
        ("inf", c(f32::INFINITY), 0x7FF0_0000_0000_0000),
        ("neg_inf", c(f32::NEG_INFINITY), 0xFFF0_0000_0000_0000),
        ("nan", c(QNAN), 0x7FF8_0000_0000_0000),
        ("snan", c(SNAN), 0x7FF8_0000_2000_0000),
        // The high half is ignored.
        ("dirty_hi", reg(-1.5, 0xDEAD_BEEF), 0xBFF8_0000_0000_0000),
        ("dirty_hi_sub", reg(MIN_SUB, 0xFFFF_FFFF), 0x36A0_0000_0000_0000),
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

/// `a` from the `f32class` draw, random high half one time in two; the
/// expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    let a = slot(rng, a);
    data(a)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        for (name, a, known) in rows() {
            let got = (low(a) as f64).to_bits();
            let known_nan = f64::from_bits(known).is_nan();
            assert!(
                got == known || (known_nan && f64::from_bits(got).is_nan()),
                "{name}: host {got:#x}, known {known:#x}"
            );
        }
    }
}
