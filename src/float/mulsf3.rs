use core::hint::cold_path;

/// The fraction field of an f32.
const MANT: u64 = 0x7f_ffff;
/// `+∞`.
const INF: u64 = 0x7f80_0000;
/// The quiet NaN `f32::NAN`.
const NAN: u64 = 0x7fc0_0000;

/// `m · 2^k` in `[2^23, 2^24)` and `es - k`, for `0 < m < 2^23` (a subnormal
/// significand): a binary search on the leading bit, by 16, 8, 4, 2 and 1.
/// The `cold_path` hints keep each step a branch over its shift (without them
/// LLVM turns the two updates into selects).
#[inline(always)]
fn mulsf_norm(mut m: u64, mut es: u64) -> (u64, u64) {
    if m < 1 << 8 {
        cold_path();
        m <<= 16;
        es = es.wrapping_sub(16);
    }
    if m < 1 << 16 {
        cold_path();
        m <<= 8;
        es = es.wrapping_sub(8);
    }
    if m < 1 << 20 {
        cold_path();
        m <<= 4;
        es = es.wrapping_sub(4);
    }
    if m < 1 << 22 {
        cold_path();
        m <<= 2;
        es = es.wrapping_sub(2);
    }
    if m < 1 << 23 {
        cold_path();
        m <<= 1;
        es = es.wrapping_sub(1);
    }
    (m, es)
}

/// `a · b` in f32, round to nearest, ties to even: overflow to `±∞`, gradual
/// underflow, the sign of a zero result the product's. A NaN operand comes
/// back quieted (`a` first, payload kept), `∞ · 0` gives `f32::NAN`.
///
/// Only the low halves of the argument registers are read, and the result is
/// the `f32`'s bits, zero-extended: callers take a softened `float` libcall
/// result as `zeroext`, which an `f32` return type would not promise (LLVM
/// leaves the high half of an `i32` return undefined), so the function
/// returns `u64`.
///
/// The 24-bit significands `x`, `y` (implicit bit set, a subnormal one
/// normalized first) multiply exactly in 64 bits: `p = x · y` is in
/// `[2^46, 2^48)`, shifted up by one bit below `2^47`. Then
/// `e1 = ea + eb - 128 + (p ≥ 2^47)` is the result's biased exponent minus
/// one; a normal result (`e1 < 254`) is `sign | e1 << 23` plus the rounded
/// top 24 bits of `p` (implicit bit included, a carry rolling into the
/// exponent, up to `∞`). A subnormal result first shifts `p` right by
/// `-e1 ≤ 24` with a sticky bit and sets `e1 = 0`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __mulsf3(a: f32, b: f32) -> u64 {
    // Kept as `u32` (each use masks or extends it) so that LLVM does not
    // zero-extend the argument registers up front.
    let a = a.to_bits();
    let b = b.to_bits();
    // The biased exponents minus one: `0..=253` for a normal operand.
    let ea1 = (a as u64 >> 23 & 0xff).wrapping_sub(1);
    let eb1 = (b as u64 >> 23 & 0xff).wrapping_sub(1);
    'special: {
        // `±0`, subnormal, `±∞` or NaN.
        if ea1 >= 254 {
            cold_path();
            break 'special;
        }
        if eb1 >= 254 {
            cold_path();
            break 'special;
        }
        let x = (a & 0x7f_ffff | 1 << 23) as u64;
        let y = (b & 0x7f_ffff | 1 << 23) as u64;
        return mulsf_tail(x, y, ea1.wrapping_add(eb1), ((a ^ b) & 0x8000_0000) as u64);
    }
    mulsf_special(a, b)
}

/// The operands of which one at least is `±0`, subnormal, `±∞` or NaN.
#[inline(always)]
fn mulsf_special(a: u32, b: u32) -> u64 {
    let sign = ((a ^ b) & 0x8000_0000) as u64;
    let aa = (a & 0x7fff_ffff) as u64;
    let ba = (b & 0x7fff_ffff) as u64;
    if aa > INF || ba > INF {
        return NAN;
    }
    if aa == INF || ba == INF {
        return if aa == 0 || ba == 0 { NAN } else { sign | INF };
    }
    if aa == 0 || ba == 0 {
        return sign;
    }
    // A subnormal operand, `m · 2^-149`, is `(m << k) · 2^(1 - k - 150)`. If
    // both are, `y` is wrong but the product underflows to `±0` anyway. The
    // exponent fields are taken in place (not the entry's `ea1`, `eb1`, so
    // that LLVM does not keep those alive for this path).
    let fa = (a & INF as u32) as u64;
    let fb = (b & INF as u32) as u64;
    let (m, other) = if fa == 0 {
        (a & 0x7f_ffff, b & 0x7f_ffff | 1 << 23)
    } else {
        (b & 0x7f_ffff, a & 0x7f_ffff | 1 << 23)
    };
    // `(1 - 1) + (eb - 1)` for `ea = 0`, or the same swapped, minus `k` below.
    let es = (fa.wrapping_add(fb) >> 23).wrapping_sub(1);
    let (m, es) = mulsf_norm(m as u64, es);
    mulsf_tail(m, other as u64, es, sign)
}

/// The product of the significands `x`, `y` in `[2^23, 2^24)`, of biased
/// exponents minus one summing to `es`, rounded and packed with `sign`.
#[inline(always)]
fn mulsf_tail(x: u64, y: u64, es: u64, sign: u64) -> u64 {
    let p = x.wrapping_mul(y);
    let t = p >> 47;
    // `t` is 0 or 1.
    let p = unsafe { (p << 1).unchecked_shr(t as u32) };
    let e1 = es.wrapping_add(t).wrapping_sub(126);
    if e1 >= 254 {
        cold_path();
        return mulsf_huge_tiny(p, e1, sign);
    }
    (sign | e1 << 23).wrapping_add(mulsf_round(p))
}

/// `p` in `[2^47, 2^48)` rounded to its top 24 bits, nearest, ties to even
/// (`2^24` on a carry).
#[inline(always)]
fn mulsf_round(p: u64) -> u64 {
    p.wrapping_add(MANT).wrapping_add(p >> 24 & 1) >> 24
}

/// A result exponent out of the normal range: `±∞`, or a subnormal result
/// (`p` shifted right by `-e1` with a sticky bit, then rounded), or `±0`.
#[inline(always)]
fn mulsf_huge_tiny(p: u64, e1: u64, sign: u64) -> u64 {
    if e1 as i64 >= 0 {
        return sign | INF;
    }
    let s = e1.wrapping_neg();
    if s >= 25 {
        return sign;
    }
    // `s` is in `1..=24`; the sticky bit is set if a bit shifted out is.
    let h = unsafe { p.unchecked_shr(s as u32) };
    let p = h | (unsafe { h.unchecked_shl(s as u32) } != p) as u64;
    sign.wrapping_add(mulsf_round(p))
}
