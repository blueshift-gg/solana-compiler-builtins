use core::{hint::cold_path, num::NonZeroU64};

/// C's `fmod` (Rust's `%` on `f64`): `x - trunc(x / y) * y`, computed exactly,
/// with the sign of `x`.
///
/// A NaN operand, `x = ±∞` or `y = ±0` give the quiet NaN `f64::NAN`;
/// `|x| < |y|` (with `y = ±∞` and `x = ±0` among them) gives `x` itself.
/// Otherwise both are finite, `y ≠ 0` and `|x| ≥ |y|`: with the significands
/// `mx`, `my` (the implicit bit included, `< 2^53`) and the exponents
/// `ex ≥ ey` (a subnormal's is that of the smallest normal), the remainder is
/// `(mx · 2^(ex - ey) mod my) · 2^ey`. The reduction shifts the running
/// remainder `r < 2^53` left by 11 bits at a time and reduces it with one
/// 64-bit `%`: eight steps per round of 88 bits, then one step per 11 bits
/// left, then one step for the last `(ex - ey) mod 11` bits (the CU cost is
/// linear in `ex - ey`, at most 499; `lean/Builtins/Float/Fmod/Spec.lean`).
/// Two subnormals (`ex = ey`) take one `%` of their bits. The exact remainder
/// `r · 2^ey` (`r < my`) is a binary64: halving steps count the shift `s` that
/// brings `r` to `[2^52, 2^53)`; the result is normal if `s ≤ ey`, else the
/// subnormal `r << ey`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fmod(x: f64, y: f64) -> f64 {
    const SIGN: u64 = 1 << 63;
    const INF: u64 = 0x7FF0_0000_0000_0000;
    const IMPLICIT: u64 = 1 << 52;
    let (a, b) = (x.to_bits(), y.to_bits());
    let ux = a & !SIGN;
    let uy = b & !SIGN;
    if ux >= INF || uy.wrapping_sub(1) >= INF {
        return f64::NAN;
    }
    if ux < uy {
        return x;
    }
    let sx = a & SIGN;
    if ux < IMPLICIT {
        // Both subnormal (`|y| ≤ |x|`), so of the same scale: the remainder of
        // the bits is the remainder's bits.
        cold_path();
        return f64::from_bits(ux % unsafe { NonZeroU64::new_unchecked(uy) } | sx);
    }
    // `x` normal: significand `2^52 + f`, exponent field `ex ≥ 1`. For `y`
    // the significand and `ey`, the exponent field less one (a subnormal's
    // significand is its bits, and its `ey` is that of the smallest normal).
    let mx = ux & (IMPLICIT - 1) | IMPLICIT;
    let (my, ey) = if uy >= IMPLICIT {
        (uy & (IMPLICIT - 1) | IMPLICIT, (uy >> 52).wrapping_sub(1))
    } else {
        cold_path();
        (uy, 0)
    };
    // `my ≠ 0`: `uy ≥ 1`, and a normal one has the implicit bit.
    let my = unsafe { NonZeroU64::new_unchecked(my) };
    let mut r = mx;
    let mut d = (ux >> 52).wrapping_sub(1).wrapping_sub(ey);
    while d >= 88 {
        r = (r << 11) % my;
        r = (r << 11) % my;
        r = (r << 11) % my;
        r = (r << 11) % my;
        r = (r << 11) % my;
        r = (r << 11) % my;
        r = (r << 11) % my;
        r = (r << 11) % my;
        d = d.wrapping_sub(88);
    }
    while d >= 11 {
        r = (r << 11) % my;
        d = d.wrapping_sub(11);
    }
    r = unsafe { r.unchecked_shl(d as u32) } % my;
    if r == 0 {
        return f64::from_bits(sx);
    }
    // Normalize: `t = r << s` with `2^52 ≤ t < 2^53`, by halving steps.
    let (mut t, mut s) = (r, 0u64);
    if t >> 21 == 0 {
        cold_path();
        t <<= 32;
        s = s.wrapping_add(32);
    }
    if t >> 37 == 0 {
        cold_path();
        t <<= 16;
        s = s.wrapping_add(16);
    }
    if t >> 45 == 0 {
        cold_path();
        t <<= 8;
        s = s.wrapping_add(8);
    }
    if t >> 49 == 0 {
        cold_path();
        t <<= 4;
        s = s.wrapping_add(4);
    }
    if t >> 51 == 0 {
        cold_path();
        t <<= 2;
        s = s.wrapping_add(2);
    }
    if t >> 52 == 0 {
        cold_path();
        t <<= 1;
        s = s.wrapping_add(1);
    }
    // A normal result `t · 2^(ey - s)`: its biased exponent `ey - s + 1`
    // comes from adding `ey - s` above the implicit bit of `t`. Otherwise
    // (`s > ey`) a subnormal, `r << ey`.
    let bits = if s <= ey {
        t.wrapping_add(ey.wrapping_sub(s) << 52)
    } else {
        unsafe { r.unchecked_shl(ey as u32) }
    };
    f64::from_bits(bits | sx)
}
