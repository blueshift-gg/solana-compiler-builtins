/// `∛x` in f64, correctly rounded (nearest; a cube root is never a tie), with
/// `cbrt(-x) = -cbrt(x)`. `±0` and `±∞` come back unchanged and a NaN comes
/// back quieted.
///
/// A nonzero finite `|x|` is `w · 2^(3q - 3118)` with `2^52 ≤ w < 2^55`: a
/// normal `x` (biased exponent `e`) has `q = (e + 2043) / 3` and its
/// significand shifted up by `e mod 3`; a subnormal one has its fraction
/// shifted up by 1 and then by a multiple of 3, `q = 681` less one per 3.
/// The cube root of `W = w · 2^107` is `∛|x| · 2^(1075 - q)`, in
/// `[2^53, 2^54)`, and `X = ⌊∛W⌋` is found in three stages:
///
/// * the seed `w' / (3·12288²) + 8192` and three integer Newton steps
///   `y ↦ (2y + w' / y²) / 3` on `w' = w >> 13` (as in `cbrtf`) give
///   `⌊∛w'⌋` or one more; one Newton step for `∛(w·2^20)` from `y · 2^11`,
///   `(y·2^12 + (w >> 2) / y²) / 3`, gives `A = ⌊∛(w·2^20)⌋` or one more, and
///   the sign of `w·2^20 - A³`, exact mod `2^64` (below `2^52` either way),
///   takes one off if it is over: `A` in `[2^24, 2^25)`, with the remainder
///   `R = w·2^20 - A³ ≤ 3A² + 3A`;
/// * the next 29 bits from the remainder: with `δ = ∛(w·2^20) - A`,
///   `R = 3A²δ + 3Aδ² + δ³`, so `2^29·δ = 2^29·R / (3A² + 3Aδ + δ²)`, and
///   `B = (R·2^12) / ((3A² + R / A - 4) >> 17)` is at most `0.1` above it:
///   `A·2^29 + B` is `X` or `X + 1`;
/// * so the odd `G = A·2^29 + t`, `t = B | 1`, is the odd integer just below
///   `∛W` or the one above it, and the sign of `W - G³` (never zero: `G³` is
///   odd, `W` even) decides: `F = (G + 1) / 2`, less one if `G³ > W`, is
///   `∛(W/8)` rounded to nearest (a cube root is never a midpoint). With
///   `K = 2^29`, `A² = ah·K + al` and `t² = th·K + tl`, `W - G³` is
///   `K³·c3 - K²·c2 - K·c1 - c0` for `c3 = R - 3t·ah`, `c2 = 3(t·al + A·th)`,
///   `c1 = 3A·tl + t·th`, `c0 = t·tl`, each in 64 bits; carrying the low
///   ones up by ceiling divisions (`d1 = ⌈c0/K⌉`, `d2 = ⌈(c1 + d1)/K⌉`,
///   `d3 = ⌈(c2 + d2)/K⌉`) leaves `c3 - d3`, of the sign of `W - G³`.
///
/// `F` in `[2^52, 2^53]` is added to `q·2^52` and the sign: its leading bit
/// makes the exponent field `q + 1` (a carry to `2^53`, `q + 2`).
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn cbrt(x: f64) -> f64 {
    let rep = x.to_bits();
    let e = (rep >> 52) & 0x7ff;
    let m = rep & 0xf_ffff_ffff_ffff;
    let mut w;
    let mut q;
    if e.wrapping_sub(1) < 2046 {
        // `q = e / 3 + 681`; `e + 2043 - 3q = e mod 3 < 3`: the unchecked shift
        // compiles the same with and without overflow checks.
        let t = e.wrapping_add(2043);
        q = t / 3;
        w = unsafe { (m | 1 << 52).unchecked_shl((t % 3) as u32) };
    } else {
        // `±0`, subnormal, `±∞` or NaN.
        core::hint::cold_path();
        if e != 0 || m == 0 {
            if m == 0 {
                return x;
            }
            return f64::from_bits(rep | 1 << 51);
        }
        w = m << 1;
        q = 681;
        if w < 1 << 7 {
            core::hint::cold_path();
            w <<= 48;
            q = q.wrapping_sub(16);
        }
        if w < 1 << 31 {
            core::hint::cold_path();
            w <<= 24;
            q = q.wrapping_sub(8);
        }
        if w < 1 << 43 {
            core::hint::cold_path();
            w <<= 12;
            q = q.wrapping_sub(4);
        }
        if w < 1 << 49 {
            core::hint::cold_path();
            w <<= 6;
            q = q.wrapping_sub(2);
        }
        if w < 1 << 52 {
            core::hint::cold_path();
            w <<= 3;
            q = q.wrapping_sub(1);
        }
    }
    // The sign and the exponent field, less one (`F ≥ 2^52` adds it).
    let top = (rep >> 63) << 63 | q << 52;
    // `⌊∛(w >> 13)⌋` or one more.
    let v = w >> 13;
    let mut y = (v / 452_984_832).wrapping_add(8192);
    y = (y.wrapping_add(y).wrapping_add(v / y.wrapping_mul(y))) / 3;
    y = (y.wrapping_add(y).wrapping_add(v / y.wrapping_mul(y))) / 3;
    y = (y.wrapping_add(y).wrapping_add(v / y.wrapping_mul(y))) / 3;
    // `A = ⌊∛(w·2^20)⌋` and its remainder.
    let z = ((y << 12).wrapping_add((w >> 2) / y.wrapping_mul(y))) / 3;
    let n = w << 20;
    let d = n.wrapping_sub(z.wrapping_mul(z).wrapping_mul(z));
    let a = z.wrapping_add((d as i64 >> 63) as u64);
    let a2 = a.wrapping_mul(a);
    let r = n.wrapping_sub(a2.wrapping_mul(a));
    // The next 29 bits, `X = A·2^29 + B` or one less.
    let p = (a2.wrapping_mul(3).wrapping_add(r / a).wrapping_sub(4)) >> 17;
    let b = (r << 12) / p;
    // `G = A·2^29 + t`, odd, and the sign of `W - G³`.
    let t = b | 1;
    let t2 = t.wrapping_mul(t);
    let (th, tl) = (t2 >> 29, t2 & 0x1fff_ffff);
    let d1 = t.wrapping_mul(tl).wrapping_add(0x1fff_ffff) >> 29;
    let c1 = a
        .wrapping_mul(tl)
        .wrapping_mul(3)
        .wrapping_add(t.wrapping_mul(th));
    let d2 = c1.wrapping_add(d1).wrapping_add(0x1fff_ffff) >> 29;
    let c2 = t
        .wrapping_mul(a2 & 0x1fff_ffff)
        .wrapping_add(a.wrapping_mul(th))
        .wrapping_mul(3);
    let d3 = c2.wrapping_add(d2).wrapping_add(0x1fff_ffff) >> 29;
    let c3 = r.wrapping_sub(t.wrapping_mul(a2 >> 29).wrapping_mul(3));
    let over = (c3.wrapping_sub(d3) as i64 >> 63) as u64;
    // `(G + 1) / 2`, less one if `G³ > W`, under the sign and exponent field.
    let f = ((a << 29).wrapping_add(t).wrapping_add(1) >> 1).wrapping_add(over);
    f64::from_bits(top.wrapping_add(f))
}
