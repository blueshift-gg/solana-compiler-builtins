use super::sqrt::isqrt54;

/// `√x` in f32, correctly rounded (nearest; a square root is never a tie).
/// `±0` and `+∞` come back unchanged, a NaN comes back quieted, and every
/// other negative input gives the quiet NaN `f32::NAN`. Only the low half of
/// the argument register is read, and the result is the `f32`'s bits,
/// zero-extended: callers take a softened `float` libcall result as
/// `zeroext`, which an `f32` return type would not promise (LLVM leaves the
/// high half of an `i32` return undefined), so the function returns `u64`.
///
/// A positive finite `x` is `h · 2^(2j)` with `2^52 ≤ h < 2^54`: a normal
/// `x` (biased exponent `e`, `e1 = e - 1`) has its significand shifted up by
/// 29 as `h`, doubled when `e1` is odd; a subnormal one by 29 plus an even
/// count `k` (and `e1 = -k`). The result's exponent field is
/// `(e1 + 128) >> 1` (`e1` wraps below 0 for a subnormal), the `64` in it
/// folded into the significand's implicit bit. `y = ⌊√h⌋` (`isqrt54`) has 27 bits, three
/// more than the result: the rounded significand `⌊√h / 8 + ½⌋` is
/// `(y + 4) >> 3` (`⌊(⌊z⌋ + 4) / 8⌋ = ⌊(z + 4) / 8⌋`), a carry to `2^24`
/// rolling into the exponent field.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn sqrtf(x: f32) -> u64 {
    let rep = x.to_bits();
    let e = (rep >> 23) as u64;
    let mut e1 = e.wrapping_sub(1);
    let m = (rep & 0x7f_ffff) as u64;
    let mut h;
    if e1 < 254 {
        h = (m | 1 << 23) << 29;
    } else {
        // `±0`, subnormal, `±∞`, NaN, or negative.
        core::hint::cold_path();
        if e != 0 || m == 0 {
            let r = rep as u64;
            if m == 0 && (e == 0 || e == 0x100 || e == 0xff) {
                return r;
            }
            if m != 0 && e & 0xff == 0xff {
                return r | 1 << 22;
            }
            return f32::NAN.to_bits() as u64;
        }
        h = m << 29;
        e1 = 0;
        if h < 1 << 38 {
            core::hint::cold_path();
            h <<= 16;
            e1 = e1.wrapping_sub(16);
        }
        if h < 1 << 46 {
            core::hint::cold_path();
            h <<= 8;
            e1 = e1.wrapping_sub(8);
        }
        if h < 1 << 50 {
            core::hint::cold_path();
            h <<= 4;
            e1 = e1.wrapping_sub(4);
        }
        if h < 1 << 52 {
            core::hint::cold_path();
            h <<= 2;
            e1 = e1.wrapping_sub(2);
        }
    }
    h <<= e1 & 1;
    // `y` is `⌊√h⌋` or one more: subtract the sign bit of `h - y²`.
    let y = isqrt54(h);
    let y = y.wrapping_add((h.wrapping_sub(y.wrapping_mul(y)) as i64 >> 63) as u64);
    (e1.wrapping_add(126) >> 1 << 23).wrapping_add(y.wrapping_add(4) >> 3)
}
