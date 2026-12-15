/// The integer square root `⌊√h⌋` of `2^52 ≤ h < 2^54` (a root in
/// `[2^26, 2^27)`), or one more.
///
/// The seed `3·2^24 + h / (3·2^26)` is the tangent of `√h` at `3·2^25`, the
/// middle of the root's range: at least `⌊√h⌋` and less than `2^23` above it.
/// An integer Newton step `y ↦ (y + h/y) / 2` from any `y ≥ ⌊√h⌋` stays at
/// least `⌊√h⌋` and maps an excess `d` to at most `d²/2^27 + 1`, so three
/// steps leave `⌊√h⌋` or `⌊√h⌋ + 1`.
#[inline(always)]
pub(crate) fn isqrt54(h: u64) -> u64 {
    let mut y = (h / (3 << 26)).wrapping_add(3 << 24);
    y = y.wrapping_add(h / y) >> 1;
    y = y.wrapping_add(h / y) >> 1;
    y.wrapping_add(h / y) >> 1
}

/// `√x`, correctly rounded (nearest; a square root is never a tie). `±0` and
/// `+∞` come back unchanged, a NaN comes back quieted, and every other
/// negative input gives the quiet NaN `f64::NAN`.
///
/// A positive finite `x` is `h · 2^(2j)` with `2^52 ≤ h < 2^54`: a normal
/// `x` (biased exponent `e`, `e1 = e - 1`) has the significand
/// `rep - (e1 << 52)` as `h`, doubled when `e1` is odd; a subnormal one is
/// shifted up by an even count `k` (and `e1 = -k`). The result's exponent
/// field is `(e1 + 1024) >> 1` (`e1` wraps below 0 for a subnormal), the
/// `512` in it folded into the significand's implicit bit. The root `s = ⌊√(h·2^52)⌋` in `[2^52, 2^53)`
/// comes from `isqrt54` and one Karatsuba step (Zimmermann's `SqrtRem`, with
/// `B = 2^26`): with `h = s'² + r'` and `(q, u) = divmod(r'·2^26, 2s')`,
/// `s0 = s'·2^26 + q` has `h·2^52 - s0² = r0 = u·2^26 - q²`, with
/// `-s0 < r0 < 2s0`: `q ≤ 2^26` and `s' ≥ 2^26` give `q² ≤ 2^52 < s0`, except
/// for `q = 2^26`, which needs `u = 0`, where `q² < s0` too. So `√(h·2^52)` is
/// above `s0 - ½` and below `s0 + 1`, and the rounded root is `s0 + 1` if
/// `r0 > s0` and `s0` otherwise (`(s + ½)² = s² + s + ¼`); a carry to `2^53`
/// rolls into the exponent field.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn sqrt(x: f64) -> f64 {
    const INFINITY: u64 = 0x7ff0_0000_0000_0000;
    let rep = x.to_bits();
    let e = rep >> 52;
    let mut e1 = e.wrapping_sub(1);
    let mut h;
    if e1 < 2046 {
        h = rep.wrapping_sub(e1 << 52);
    } else {
        // `±0`, subnormal, `±∞`, NaN, or negative.
        core::hint::cold_path();
        if e != 0 || rep == 0 {
            if rep << 1 == 0 || rep == INFINITY {
                return x;
            }
            if rep << 1 > INFINITY << 1 {
                return f64::from_bits(rep | (1 << 51));
            }
            return f64::NAN;
        }
        h = rep;
        e1 = 0;
        if h < 1 << 22 {
            core::hint::cold_path();
            h <<= 32;
            e1 = e1.wrapping_sub(32);
        }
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
    let y = isqrt54(h);
    // `r' = h - y²` is in `[-(2y - 1), 2y]`, so `num = (r' + 2y)·2^26` is
    // nonnegative, and `q' = num / 2y` is `⌊r'·2^26 / 2y⌋ + 2^26`.
    let den = y << 1;
    let num = h.wrapping_sub(y.wrapping_mul(y)).wrapping_add(den) << 26;
    let q1 = num / den;
    let u = num.wrapping_sub(q1.wrapping_mul(den));
    let q = q1.wrapping_sub(1 << 26);
    let s = (y << 26).wrapping_add(q);
    let r = (u << 26).wrapping_sub(q.wrapping_mul(q)) as i64;
    f64::from_bits(
        (e1.wrapping_add(1022) >> 1 << 52)
            .wrapping_add(s)
            .wrapping_add((r > s as i64) as u64),
    )
}
