use core::{hint::cold_path, num::NonZeroU64};

/// C's `fmodf` (Rust's `%` on `f32`): `x - trunc(x / y) * y`, computed exactly,
/// with the sign of `x`.
///
/// The f32 twin of [`super::fmod::fmod`]: a NaN operand, `x = ±∞` or
/// `y = ±0` give the quiet NaN `f32::NAN`; `|x| < |y|` gives `x`; otherwise
/// the remainder is `(mx · 2^(ex - ey) mod my) · 2^ey` with the significands
/// `mx`, `my < 2^24` and the exponents `ex ≥ ey` (a subnormal's is that of the
/// smallest normal). The reduction shifts the running remainder `r < 2^24`
/// left by 40 bits at a time and reduces it with one 64-bit `%`, then once
/// more by the last `(ex - ey) mod 40` bits. Only the low 32 bits of the
/// argument registers are read, and the result is zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fmodf(x: f32, y: f32) -> u64 {
    const SIGN: u64 = 1 << 31;
    const INF: u64 = 0x7F80_0000;
    let (a, b) = (x.to_bits() as u64, y.to_bits() as u64);
    let ux = a & (SIGN - 1);
    let uy = b & (SIGN - 1);
    if ux >= INF || uy.wrapping_sub(1) >= INF {
        return 0x7FC0_0000;
    }
    let sx = a & SIGN;
    // `ux` itself for `|x| < |y|`: computed (masked) on every path, so that the
    // result stays below `2^32` (`x` unchanged would leave `r1`'s high half).
    let bits = if ux < uy { ux } else { rem(ux, uy) };
    bits | sx
}

/// The magnitude bits of `|x| mod |y|` for finite `|x| ≥ |y| > 0`
/// (`ux`, `uy` below `0x7F80_0000`), `0` for a zero remainder.
#[inline(always)]
fn rem(ux: u64, uy: u64) -> u64 {
    const IMPLICIT: u64 = 1 << 23;
    // `(significand, exponent - 1)` of a finite nonzero magnitude: a normal
    // `E·2^23 + f` gives `(2^23 + f, E - 1)`, a subnormal `f` gives `(f, 0)`.
    let (mx, ex) = if ux >= IMPLICIT {
        (ux & (IMPLICIT - 1) | IMPLICIT, (ux >> 23).wrapping_sub(1))
    } else {
        (ux, 0)
    };
    let (my, ey) = if uy >= IMPLICIT {
        (uy & (IMPLICIT - 1) | IMPLICIT, (uy >> 23).wrapping_sub(1))
    } else {
        (uy, 0)
    };
    // `my ≠ 0`: `uy ≥ 1`, and a normal one has the implicit bit.
    let my = unsafe { NonZeroU64::new_unchecked(my) };
    let mut r = mx;
    let mut d = ex.wrapping_sub(ey);
    while d >= 40 {
        r = (r << 40) % my;
        d = d.wrapping_sub(40);
    }
    r = unsafe { r.unchecked_shl(d as u32) } % my;
    if r == 0 {
        return 0;
    }
    // Normalize: `t = r << s` with `2^23 ≤ t < 2^24`, by halving steps.
    let (mut t, mut s) = (r, 0u64);
    if t >> 8 == 0 {
        cold_path();
        t <<= 16;
        s = s.wrapping_add(16);
    }
    if t >> 16 == 0 {
        cold_path();
        t <<= 8;
        s = s.wrapping_add(8);
    }
    if t >> 20 == 0 {
        cold_path();
        t <<= 4;
        s = s.wrapping_add(4);
    }
    if t >> 22 == 0 {
        cold_path();
        t <<= 2;
        s = s.wrapping_add(2);
    }
    if t >> 23 == 0 {
        cold_path();
        t <<= 1;
        s = s.wrapping_add(1);
    }
    // A normal result `t · 2^(ey - s)`, or (`s > ey`) a subnormal `r << ey`.
    if s <= ey {
        t.wrapping_add(ey.wrapping_sub(s) << 23)
    } else {
        unsafe { r.unchecked_shl(ey as u32) }
    }
}
