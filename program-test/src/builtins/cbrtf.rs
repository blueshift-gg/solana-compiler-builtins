//! `cbrtf`: f32 cube root, correctly rounded.
//!
//! Payload: `[a][expected: u64]`, one slot each; `a` is the argument register
//! (the f32 bits in the low half, see [`crate::host::f32class`]) and
//! `expected` is [`reference`] of its low half, zero-extended, compared with
//! the whole of `r0` (`MODE_EXACT`): the correctly rounded cube root (nearest,
//! ties to even), `±0` and `±∞` unchanged, a NaN quieted (its payload kept).
//! `run` calls the `cbrtf` symbol directly through a black-boxed function
//! pointer that takes and returns the registers as `u64`.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn cbrtf(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u64(), r.u64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(u64) -> u64 = core::hint::black_box(cbrtf);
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

/// The significand and exponent of a positive finite f32: `m · 2^e`.
#[cfg(not(target_arch = "bpf"))]
fn decode(bits: u32) -> (u128, i32) {
    let e = (bits >> 23 & 0xff) as i32;
    let m = (bits & 0x7f_ffff) as u128;
    if e == 0 {
        (m, -149)
    } else {
        (m | 1 << 23, e - 150)
    }
}

/// The order of `a · 2^i` and `b · 2^j` (the shift stays below 128 bits for
/// the nearby values compared here).
#[cfg(not(target_arch = "bpf"))]
fn cmp(a: u128, i: i32, b: u128, j: i32) -> core::cmp::Ordering {
    if i >= j {
        let s = (i - j) as u32;
        assert!(s < a.leading_zeros());
        (a << s).cmp(&b)
    } else {
        let s = (j - i) as u32;
        assert!(s < b.leading_zeros());
        a.cmp(&(b << s))
    }
}

/// The correctly rounded cube root of a positive finite `x`, exactly: the f32
/// `r` near the host's `f64` root whose rounding interval holds `x`, that is
/// `(r - ½ulp)³ < x < (r + ½ulp)³` (a cube root is never a midpoint), compared
/// as integers. Independent of the builtin's algorithm.
#[cfg(not(target_arch = "bpf"))]
fn cbrt_pos(x: f32) -> f32 {
    use core::cmp::Ordering::{Greater, Less};
    let (xm, xe) = decode(x.to_bits());
    let c = (x as f64).cbrt() as f32;
    let mut found = None;
    for d in -2i32..=2 {
        let r = (c.to_bits() as i32 + d) as u32;
        let (rm, re) = decode(r);
        // the midpoints below and above `r` (below a power of two, a quarter ulp)
        let (lm, le) = if rm == 1 << 23 {
            (4 * rm - 1, re - 2)
        } else {
            (2 * rm - 1, re - 1)
        };
        let (um, ue) = (2 * rm + 1, re - 1);
        if cmp(lm * lm * lm, 3 * le, xm, xe) == Less && cmp(um * um * um, 3 * ue, xm, xe) == Greater
        {
            assert!(found.is_none());
            found = Some(r);
        }
    }
    f(found.expect("a rounding interval holds x"))
}

/// The builtin's result: the correctly rounded cube root, `±0`, `±∞`
/// unchanged, a NaN quieted.
#[cfg(not(target_arch = "bpf"))]
pub fn reference(a: f32) -> f32 {
    if a.is_nan() {
        f(a.to_bits() | 1 << 22)
    } else if a == 0.0 || a.is_infinite() {
        a
    } else {
        let r = cbrt_pos(a.abs());
        if a < 0.0 {
            -r
        } else {
            r
        }
    }
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: u64) -> Vec<u8> {
    let expected = reference(low(a)).to_bits() as u64;
    let payload: Vec<u8> = [a, expected].iter().flat_map(|v| v.to_le_bytes()).collect();
    encode("cbrtf", MODE_EXACT, &payload)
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
        ("eight", c(8.0)),
        ("neg_eight", c(-8.0)),
        ("eighth", c(0.125)),
        ("normal", c(std::f32::consts::PI)),
        ("neg_normal", c(-std::f32::consts::E)),
        ("exact_cube", c(16581375.0)),
        ("below_eight", c(f(0x40FF_FFFF))),
        ("below_one", c(f(0x3F7F_FFFF))),
        ("max", c(f32::MAX)),
        ("neg_max", c(-f32::MAX)),
        ("min_normal", c(f32::MIN_POSITIVE)),
        ("min_sub", c(MIN_SUB)),
        ("neg_min_sub", c(-MIN_SUB)),
        ("max_sub", c(MAX_SUB)),
        ("sub_mid", c(f(0x0000_1234))),
        ("inf", c(f32::INFINITY)),
        ("neg_inf", c(f32::NEG_INFINITY)),
        ("nan", c(QNAN)),
        ("snan", c(SNAN)),
        ("neg_nan", c(f(0xFFC0_0001))),
        ("neg_snan", c(f(0xFF80_0001))),
        // The costliest input: a subnormal of 1 or 2 significant bits (all
        // three steps of the normalization).
        ("worst_cu", c(f(0x0000_0003))),
        // The high half is ignored, on every path.
        ("dirty_hi", reg(2.0, 0xDEAD_BEEF)),
        ("dirty_hi_neg", reg(-2.0, 0xFFFF_FFFF)),
        ("dirty_hi_sub", reg(MIN_SUB, 0xFFFF_FFFF)),
        ("dirty_hi_zero", reg(0.0, 0xFFFF_FFFF)),
        ("dirty_hi_neg_zero", reg(-0.0, 0xDEAD_BEEF)),
        ("dirty_hi_inf", reg(f32::INFINITY, 0xFFFF_FFFF)),
        ("dirty_hi_neg_inf", reg(f32::NEG_INFINITY, 0x8000_0000)),
        ("dirty_hi_nan", reg(SNAN, 0xFFFF_FFFF)),
        ("dirty_hi_neg_nan", reg(f(0xFFC0_0001), 0xDEAD_BEEF)),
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

/// `a` from the `f32class` draw half of the time, otherwise any bit pattern;
/// random high half one time in two.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = if rng.bool() {
        draw(rng)
    } else {
        f(rng.next_u64() as u32)
    };
    let a = slot(rng, a);
    data(a)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        assert_eq!(reference(8.0).to_bits(), 0x4000_0000);
        assert_eq!(reference(-8.0).to_bits(), 0xC000_0000);
        assert_eq!(reference(1.0).to_bits(), 0x3F80_0000);
        assert_eq!(reference(-0.0).to_bits(), 0x8000_0000);
        assert_eq!(reference(f32::NEG_INFINITY).to_bits(), 0xFF80_0000);
        assert_eq!(reference(SNAN).to_bits(), 0x7FC0_0001);
        assert_eq!(reference(QNAN).to_bits(), 0x7FC0_0000);
        // ∛2 and ∛(2^-149) = 2^-50 · ∛2
        assert_eq!(reference(2.0).to_bits(), 0x3FA1_4518);
        assert_eq!(reference(MIN_SUB).to_bits(), 0x26A1_4518);
    }
}
