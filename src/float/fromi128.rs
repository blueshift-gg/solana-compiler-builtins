//! The u128-to-float cores shared by `__floatuntidf`/`__floattidf`
//! (`u128_f64_bits`) and `__floatuntisf`/`__floattisf` (`u128_f32_bits`), on
//! the value as two 64-bit halves; the signed ones convert the magnitude
//! (`abs128`) and OR the sign into the result.

use core::hint::cold_path;

/// The magnitude of the `i128` `hi:lo` (at most `2^127`), negated on the
/// halves: `-lo`, and `-hi` minus the borrow `lo != 0` (LLVM selects
/// `-1`/`0 - hi`; a branch on the borrow cost more).
#[inline(always)]
pub(crate) fn abs128(lo: u64, hi: u64) -> (u64, u64) {
    if (hi as i64) < 0 {
        cold_path();
        let l = lo.wrapping_neg();
        // The borrow, `lo != 0`, as bit 63 of `lo | -lo`.
        return (l, hi.wrapping_neg().wrapping_sub((lo | l) >> 63));
    }
    (lo, hi)
}

/// The leading zeros of `h != 0`, by a binary search on its high word (the
/// `cold_path` hints keep each step a branch over its shift; see `u32_bits`).
#[inline(always)]
fn clz(h: u64) -> u32 {
    let mut w = h >> 32;
    let mut n: u32 = 0;
    if w == 0 {
        cold_path();
        w = h;
        n = 32;
    }
    if w < 1 << 16 {
        cold_path();
        w <<= 16;
        n = n.wrapping_add(16);
    }
    if w < 1 << 24 {
        cold_path();
        w <<= 8;
        n = n.wrapping_add(8);
    }
    if w < 1 << 28 {
        cold_path();
        w <<= 4;
        n = n.wrapping_add(4);
    }
    if w < 1 << 30 {
        cold_path();
        w <<= 2;
        n = n.wrapping_add(2);
    }
    if w < 1 << 31 {
        cold_path();
        n = n.wrapping_add(1);
    }
    n
}

/// The float bits of `hi:lo` (`hi · 2^64 + lo`), rounded to nearest, ties
/// to even, for a format with `P` fraction bits (52 or 23), so `63 - P`
/// dropped bits `K`, and the exponent field `E` of `2^63` minus one (the
/// implicit bit of the rounded significand adds it back); `0` gives `+0`.
///
/// The leading word (`hi`, or `lo` if `hi = 0`) is normalized to bit 63, the
/// shift `n` counted by [`clz`]. With `hi != 0` the 64-bit window `top` takes
/// the bits of `lo` shifted in, and its bit 0 is set if any bit of `lo` falls
/// below it (sticky: the window drops `K ≥ 11` bits, so bit 0 lies below the
/// rounding bit), and its exponent is 64 higher. The significand is
/// `top >> K`, rounded up when the `K` dropped bits (shifted to the top of
/// `d`) exceed half, or equal it with an odd significand; a carry rolls into
/// the exponent field (up to the infinity's, for f32).
#[inline(always)]
fn u128_bits<const P: u32, const E: u64>(lo: u64, hi: u64) -> u64 {
    let top;
    let n;
    let e;
    if hi == 0 {
        if lo == 0 {
            return 0;
        }
        n = clz(lo);
        top = lo.wrapping_shl(n);
        e = E;
    } else {
        n = clz(hi);
        let mut t = hi.wrapping_shl(n) | (lo >> 1).wrapping_shr(n ^ 63);
        if lo.wrapping_shl(n) != 0 {
            t |= 1;
        }
        top = t;
        e = E + 64;
    }
    let m = top >> (63 - P);
    let d = top << (P + 1);
    let adj = d.wrapping_sub((d >> 63) & !m) >> 63;
    (e.wrapping_sub(n as u64) << P).wrapping_add(m.wrapping_add(adj))
}

/// The f64 bits of the `u128` `hi:lo`, rounded to nearest, ties to even.
#[inline(always)]
pub(crate) fn u128_f64_bits(lo: u64, hi: u64) -> u64 {
    u128_bits::<52, 1085>(lo, hi)
}

/// The f32 bits of the `u128` `hi:lo`, rounded to nearest, ties to even
/// (`2^128` and up to infinity), zero-extended.
#[inline(always)]
pub(crate) fn u128_f32_bits(lo: u64, hi: u64) -> u64 {
    u128_bits::<23, 189>(lo, hi)
}
