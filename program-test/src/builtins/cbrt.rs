//! `cbrt`: f64 cube root, correctly rounded.
//!
//! Payload: `[a: f64][expected: f64]`, one slot each, compared bit-exactly
//! (`MODE_EXACT`): `expected` is [`reference`], the correctly rounded cube
//! root (nearest, ties to even), `±0` and `±∞` unchanged, a NaN quieted (its
//! payload kept). `run` calls the `cbrt` symbol directly through a
//! black-boxed function pointer.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_unary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn cbrt(a: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let op: unsafe extern "C" fn(f64) -> f64 = core::hint::black_box(cbrt);
    measure_f64_unary(mode, r, move |a| unsafe { op(a) })
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        f64class::{data, draw, f, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// A 256-bit unsigned integer, little-endian 64-bit limbs.
#[cfg(not(target_arch = "bpf"))]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct U256([u64; 4]);

#[cfg(not(target_arch = "bpf"))]
impl U256 {
    fn from_u128(v: u128) -> Self {
        U256([v as u64, (v >> 64) as u64, 0, 0])
    }

    fn mul_u64(self, m: u64) -> Self {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for (o, l) in out.iter_mut().zip(self.0) {
            let p = l as u128 * m as u128 + carry;
            *o = p as u64;
            carry = p >> 64;
        }
        assert_eq!(carry, 0, "overflow");
        U256(out)
    }

    fn shl(self, s: u32) -> Self {
        assert!(s < 256 && self.bits() + s <= 256, "overflow");
        let (w, b) = ((s / 64) as usize, s % 64);
        let mut out = [0u64; 4];
        for i in (w..4).rev() {
            let lo = self.0[i - w];
            let below = if b > 0 && i > w {
                self.0[i - w - 1] >> (64 - b)
            } else {
                0
            };
            out[i] = if b > 0 { lo << b | below } else { lo };
        }
        U256(out)
    }

    fn bits(self) -> u32 {
        (0..4)
            .rev()
            .find(|&i| self.0[i] != 0)
            .map_or(0, |i| 64 * i as u32 + 64 - self.0[i].leading_zeros())
    }

    fn cmp_value(&self, other: &Self) -> core::cmp::Ordering {
        self.0.iter().rev().cmp(other.0.iter().rev())
    }
}

/// The significand and exponent of a positive finite f64: `m · 2^e`.
#[cfg(not(target_arch = "bpf"))]
fn decode(bits: u64) -> (u64, i32) {
    let e = (bits >> 52 & 0x7ff) as i32;
    let m = bits & ((1 << 52) - 1);
    if e == 0 {
        (m, -1074)
    } else {
        (m | 1 << 52, e - 1075)
    }
}

/// The order of `c³ · 2^(3i)` and `x · 2^j` (shifts stay below 256 bits for
/// the nearby values compared here).
#[cfg(not(target_arch = "bpf"))]
fn cmp_cube(c: u64, i: i32, x: u64, j: i32) -> core::cmp::Ordering {
    let cube = U256::from_u128(c as u128 * c as u128).mul_u64(c);
    let x = U256::from_u128(x as u128);
    let i = 3 * i;
    if i >= j {
        cube.shl((i - j) as u32).cmp_value(&x)
    } else {
        cube.cmp_value(&x.shl((j - i) as u32))
    }
}

/// The correctly rounded cube root of a positive finite `x`, exactly: the f64
/// `r` near the host's root whose rounding interval holds `x`, that is
/// `(r - ½ulp)³ < x < (r + ½ulp)³` (a cube root is never a midpoint), compared
/// as integers. Independent of the builtin's algorithm.
#[cfg(not(target_arch = "bpf"))]
fn cbrt_pos(x: f64) -> f64 {
    use core::cmp::Ordering::{Greater, Less};
    let (xm, xe) = decode(x.to_bits());
    let c = x.cbrt();
    let mut found = None;
    for d in -2i64..=2 {
        let r = (c.to_bits() as i64 + d) as u64;
        let (rm, re) = decode(r);
        // the midpoints below and above `r` (below a power of two, a quarter ulp)
        let (lm, le) = if rm == 1 << 52 {
            (4 * rm - 1, re - 2)
        } else {
            (2 * rm - 1, re - 1)
        };
        let (um, ue) = (2 * rm + 1, re - 1);
        if cmp_cube(lm, le, xm, xe) == Less && cmp_cube(um, ue, xm, xe) == Greater {
            assert!(found.is_none());
            found = Some(r);
        }
    }
    f(found.expect("a rounding interval holds x"))
}

/// The builtin's result: the correctly rounded cube root, `±0`, `±∞`
/// unchanged, a NaN quieted.
#[cfg(not(target_arch = "bpf"))]
pub fn reference(a: f64) -> f64 {
    if a.is_nan() {
        f(a.to_bits() | 1 << 51)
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

/// A positive f64 whose cube root is near a rounding midpoint or an exact
/// cube: the top 53 bits of `m³` or of `(2m + 1)³` for a random 53-bit `m`,
/// moved by up to two ulps, in a random binade (subnormals included), of
/// either sign.
#[cfg(not(target_arch = "bpf"))]
pub fn near_midpoint(rng: &mut Rng) -> f64 {
    let m = 1 << 52 | rng.next_u64() & ((1 << 52) - 1);
    let c = if rng.bool() { m } else { 2 * m + 1 };
    let cube = U256::from_u128(c as u128 * c as u128).mul_u64(c);
    let s = cube.bits() - 53;
    // the top 53 bits: `cube >> s`, from the two limbs that hold them
    let (w, b) = ((s / 64) as usize, s % 64);
    let lo = cube.0[w] as u128 | (cube.0.get(w + 1).copied().unwrap_or(0) as u128) << 64;
    let top = (lo >> b) as u64;
    let frac = top.wrapping_add(rng.below(5)).wrapping_sub(2) & ((1 << 52) - 1);
    let bits = (rng.bool() as u64) << 63 | rng.below(0x7ff) << 52 | frac;
    f(bits)
}

#[cfg(not(target_arch = "bpf"))]
fn row(a: f64) -> Vec<u8> {
    data("cbrt", MODE_EXACT, &[a], reference(a))
}

/// `(scenario name, a)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, f64)> {
    vec![
        ("pos_zero", 0.0),
        ("neg_zero", -0.0),
        ("one", 1.0),
        ("two", 2.0),
        ("four", 4.0),
        ("eight", 8.0),
        ("neg_eight", -8.0),
        ("eighth", 0.125),
        ("normal", std::f64::consts::PI),
        ("neg_normal", -std::f64::consts::E),
        ("exact_cube", 27_000_000_000_000_000_000.0),
        ("big_cube", f(0x4fdf_ffff_ffff_fffe)),
        ("below_eight", f(0x401F_FFFF_FFFF_FFFF)),
        ("below_one", f(0x3FEF_FFFF_FFFF_FFFF)),
        ("max", f64::MAX),
        ("neg_max", -f64::MAX),
        ("min_normal", f64::MIN_POSITIVE),
        ("min_sub", MIN_SUB),
        ("neg_min_sub", -MIN_SUB),
        ("max_sub", MAX_SUB),
        ("sub_mid", f(0x0000_0000_1234_5678)),
        ("inf", f64::INFINITY),
        ("neg_inf", f64::NEG_INFINITY),
        ("nan", QNAN),
        ("snan", SNAN),
        ("neg_nan", f(0xFFF8_0000_0000_0001)),
        ("neg_snan", f(0xFFF0_0000_0000_0001)),
        // The costliest input: a subnormal whose normalization takes the
        // last four steps (24, 12, 6 and 3 bits).
        ("worst_cu", f(0x40)),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a)| Scenario { name, data: row(a) })
        .collect()
}

/// `a` from the `f64class` draw half of the time, otherwise near a rounding
/// midpoint or an exact cube.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = if rng.bool() {
        draw(rng)
    } else {
        near_midpoint(rng)
    };
    row(a)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        assert_eq!(reference(8.0).to_bits(), 2.0f64.to_bits());
        assert_eq!(reference(-8.0).to_bits(), (-2.0f64).to_bits());
        assert_eq!(reference(1.0).to_bits(), 1.0f64.to_bits());
        assert_eq!(reference(27e18).to_bits(), 3e6f64.to_bits());
        assert_eq!(reference(-0.0).to_bits(), (-0.0f64).to_bits());
        assert_eq!(reference(f64::NEG_INFINITY), f64::NEG_INFINITY);
        assert_eq!(reference(SNAN).to_bits(), 0x7FF8_0000_0000_0001);
        assert_eq!(reference(QNAN).to_bits(), 0x7FF8_0000_0000_0000);
        // ∛2, and ∛(2^-1074) = 2^-358
        assert_eq!(reference(2.0).to_bits(), 0x3FF4_28A2_F98D_728B);
        assert_eq!(reference(MIN_SUB).to_bits(), 0x2990_0000_0000_0000);
    }
}
