use core::hint::cold_path;

const SIGN: u64 = 1 << 63;
const INF: u64 = 0x7FF0_0000_0000_0000;
const QNAN: u64 = 0x7FF8_0000_0000_0000;
const FRAC: u64 = (1 << 52) - 1;
const IMPLICIT: u64 = 1 << 52;
const LO32: u64 = 0xFFFF_FFFF;

/// `x · y + z` in f64, computed exactly and rounded once to nearest, ties to
/// even (IEEE 754-2019 `fusedMultiplyAdd`). A NaN result is a quiet NaN:
/// `z` itself for a quiet NaN `z` and finite `x`, `y`, else `f64::NAN`.
///
/// A finite operand is its significand `m` (with the implicit bit, or the
/// fraction of a subnormal or zero) times `2^(e - 1075)`, `e` its biased
/// exponent (1 for a subnormal or zero). The product's significand
/// `m_x · m_y` and `z`'s are placed in 128-bit words (`hi`, `lo`) at
/// `p = (m_x · m_y) << 19` and `q = m_z << 72`, both below `2^125`, with the
/// exponents of their last bits. The one with the smaller exponent is shifted
/// right by the difference ([`jam`]), the bits shifted out ORed into its last
/// bit (a sticky bit). The sum or difference `s` is then the exact value, its
/// last bit made odd where bits were lost; it rounds alike as long as the
/// rounding point is at least two places above that bit, which holds as bits
/// are lost only when `s ≥ 2^54` or when its last bit lies below `2^-1076`.
/// The top 63 bits of `s` (`[2^62, 2^63)`, the rest ORed into the last bit)
/// are then rounded once: 10 bits off for a normal result, more for a
/// subnormal one. For `z = ±0` (and `x`, `y` finite and nonzero) the sum is
/// the product itself, at its own exponent: no alignment, no addition.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fma(x: f64, y: f64, z: f64) -> f64 {
    let (a, b, c) = (x.to_bits(), y.to_bits(), z.to_bits());
    let ea = a >> 52 & 0x7FF;
    let eb = b >> 52 & 0x7FF;
    let ec = c >> 52 & 0x7FF;
    // `x · y = p · 2^(ea + eb - 2169)`, `z = q · 2^(ec - 1147)` (`p`, `q`
    // below); `d` is the difference of those exponents, `e` the biased
    // exponent of the result minus 1 for a sum `s = sh·2^64 + sl` (at `q`'s
    // exponent, or the product's for `z = ±0`) with `sh` in `[2^61, 2^62)`;
    // `sign` the result's sign bit.
    let (mut sh, mut sl, mut e, mut sign);
    'sum: {
        let (ma, mb, mc, d, sg);
        // `(e + 1) & 0x7FE` is 0 for a special exponent field (0 or 2047)
        // only.
        let t = |e: u64| e.wrapping_add(1) & 0x7FE;
        if t(ea).wrapping_mul(t(eb)).wrapping_mul(t(ec)) == 0 {
            cold_path();
            if ea == 0x7FF || eb == 0x7FF {
                // An infinite or NaN factor: NaN for a NaN operand, an
                // infinity times zero (with no NaN, one factor infinite,
                // `|x| ^ |y| = ∞` exactly when the other is zero), or
                // `∞ - ∞`.
                if a << 1 > INF << 1
                    || b << 1 > INF << 1
                    || (ec == 0x7FF && c << 12 != 0)
                    || (a ^ b) << 1 == INF << 1
                    || (ec == 0x7FF && (a ^ b ^ c) & SIGN != 0)
                {
                    return f64::from_bits(QNAN);
                }
                return f64::from_bits(INF | (a ^ b) & SIGN);
            }
            if ec == 0x7FF {
                // A finite product and an infinite or NaN `z`: `z`, quieted
                // if it is a signaling NaN (a fraction below `2^51` but not
                // 0).
                cold_path();
                if (c << 12) as i64 > 0 {
                    cold_path();
                    return f64::from_bits(QNAN);
                }
                return z;
            }
            let sp = (a ^ b) & SIGN;
            let (aa, ab, ac) = (a & !SIGN, b & !SIGN, c & !SIGN);
            if aa == 0 || ab == 0 {
                // An exact zero product: `z`, or `-0` for two negative zeros.
                if ac == 0 {
                    return f64::from_bits(sp & c);
                }
                return z;
            }
            // A subnormal factor: its fraction at exponent 1 (one more than
            // its exponent field).
            let (ta, tb) = (normal(aa), normal(ab));
            ma = aa & FRAC | ta << 52;
            mb = ab & FRAC | tb << 52;
            let (ea, eb) = (ea | ta ^ 1, eb | tb ^ 1);
            if ac == 0 {
                // `z = ±0`: the sum is the product, at its exponent.
                (sh, sl) = product(ma, mb);
                e = ea.wrapping_add(eb).wrapping_sub(1022);
                sign = sp;
                break 'sum;
            }
            let tc = normal(c);
            mc = c & FRAC | tc << 52;
            let ec = ec | tc ^ 1;
            d = ea.wrapping_add(eb).wrapping_sub(ec).wrapping_sub(1022);
            e = ec;
            sg = sp | (a ^ b ^ c) >> 63;
        } else {
            d = ea.wrapping_add(eb).wrapping_sub(ec).wrapping_sub(1022);
            e = ec;
            sg = (a ^ b) & SIGN | (a ^ b ^ c) >> 63;
            ma = a & FRAC | IMPLICIT;
            mb = b & FRAC | IMPLICIT;
            mc = c & FRAC | IMPLICIT;
        }
        let (mut ph, mut pl) = product(ma, mb);
        // `q = mc << 72`.
        let (mut qh, mut ql) = (mc << 8, 0u64);
        if (d as i64) >= 0 {
            (qh, ql) = jam_q(qh, d);
            e = e.wrapping_add(d);
        } else {
            (ph, pl) = jam_p(ph, pl, d.wrapping_neg());
        }
        // `sg`: the product's sign bit, and 1 when `z`'s sign differs.
        sign = sg;
        if sg & 1 == 0 {
            sl = pl.wrapping_add(ql);
            sh = ph.wrapping_add(qh).wrapping_add((sl < ql) as u64);
        } else {
            sign = sg.wrapping_sub(1);
            sl = pl.wrapping_sub(ql);
            sh = ph.wrapping_sub(qh).wrapping_sub((pl < ql) as u64);
            if (sh as i64) < 0 {
                sign ^= SIGN;
                sh = (!sh).wrapping_add((sl == 0) as u64);
                sl = sl.wrapping_neg();
            }
        }
    }
    // `w`: the top bits of `s` from `sh`, the rest of `s` ORed into its last
    // bit (a sticky bit), which the normalization below shifts by at most 7,
    // still below the rounding's half-ulp bit (`2^8`).
    let mut w;
    if sh >= 1 << 54 {
        w = sh | (sl != 0) as u64;
    } else {
        // A cancellation (only `|d| ≤ 1` cancels more than one bit).
        cold_path();
        if sh | sl == 0 {
            // An exact cancellation: `+0`.
            return 0.0;
        }
        if sh == 0 {
            cold_path();
            // The sum is below `2^64`: shift it up by 62 (`sh` is 0 only for
            // `s < 4`).
            sh = sl >> 2;
            sl <<= 62;
            e = e.wrapping_sub(62);
        }
        // Shift `sh` (and `sl` after it) up by `n` to `[2^54, 2^62)`.
        let mut n = 0u64;
        if sh < 1 << 30 {
            cold_path();
            sh <<= 32;
            n = 32;
        }
        if sh < 1 << 46 {
            cold_path();
            sh <<= 16;
            n = n.wrapping_add(16);
        }
        if sh < 1 << 54 {
            cold_path();
            sh <<= 8;
            n = n.wrapping_add(8);
        }
        w = sh
            | (sl >> 1).wrapping_shr(63u64.wrapping_sub(n) as u32)
            | (sl.wrapping_shl(n as u32) != 0) as u64;
        e = e.wrapping_sub(n);
    }
    // Normalize `w` to `[2^61, 2^62)`.
    if w < 1 << 58 {
        cold_path();
        w <<= 4;
        e = e.wrapping_sub(4);
    }
    if w < 1 << 60 {
        cold_path();
        w <<= 2;
        e = e.wrapping_sub(2);
    }
    if w < 1 << 61 {
        cold_path();
        w <<= 1;
        e = e.wrapping_sub(1);
    }
    if e < 2046 {
        let r = w.wrapping_add(0xFF).wrapping_add((w >> 9) & 1) >> 9;
        return f64::from_bits((e << 52).wrapping_add(r) | sign);
    }
    if (e as i64) >= 0 {
        return f64::from_bits(INF | sign);
    }
    // A subnormal result (or zero): round off `9 - e` bits, at most 63 (`w`
    // is below `2^62`, so from 63 bits on it rounds to zero).
    let k = 9u64.wrapping_sub(e).min(63) as u32;
    let half = (1u64.wrapping_shl(k) >> 1).wrapping_sub(1);
    let r = w
        .wrapping_add(half)
        .wrapping_add(w.wrapping_shr(k) & 1)
        .wrapping_shr(k);
    f64::from_bits(r | sign)
}

/// `p = (ma · mb) << 19 = (ma << 10) · (mb << 9)` as `(high, low)` words,
/// from 32-bit halves: the high halves are below `2^31` and `2^30`, so the
/// middle sum stays below `2^64`.
#[inline(always)]
fn product(ma: u64, mb: u64) -> (u64, u64) {
    let (ah, al, bh, bl) = (ma >> 22, ma << 42 >> 32, mb >> 23, mb << 41 >> 32);
    let t0 = al.wrapping_mul(bl);
    let mid = ah
        .wrapping_mul(bl)
        .wrapping_add(al.wrapping_mul(bh))
        .wrapping_add(t0 >> 32);
    (
        ah.wrapping_mul(bh).wrapping_add(mid >> 32),
        t0 & LO32 | mid << 32,
    )
}

/// 1 for an f64 `a` with a nonzero exponent field, else 0: `(a & E) + E` with
/// `E` the exponent field's mask reaches `2^63` exactly when `a & E ≠ 0`.
#[inline(always)]
fn normal(a: u64) -> u64 {
    (a & INF).wrapping_add(INF) >> 63
}

/// `h << 64` shifted right by `k`, the bits shifted out ORed into the last
/// bit (`h < 2^63`, so from `k = 127` on only the sticky bit is left). No bit
/// is lost below `k = 64`.
#[inline(always)]
fn jam_q(h: u64, k: u64) -> (u64, u64) {
    if k < 64 {
        (
            h.wrapping_shr(k as u32),
            (h << 1).wrapping_shl(63u64.wrapping_sub(k) as u32),
        )
    } else {
        cold_path();
        (0, jam64(h, k.wrapping_sub(64)))
    }
}

/// The 128-bit `(h, l)` shifted right by `k ≥ 1`, the bits shifted out ORed
/// into the last bit (`h < 2^63`, so from `k = 127` on only the sticky bit is
/// left).
#[inline(always)]
fn jam_p(h: u64, l: u64, k: u64) -> (u64, u64) {
    if k < 64 {
        let k = k as u32;
        let mask = 1u64.wrapping_shl(k).wrapping_sub(1);
        let sticky = (l & mask).wrapping_add(mask).wrapping_shr(k);
        (
            h.wrapping_shr(k),
            l.wrapping_shr(k) | h.wrapping_shl(64u32.wrapping_sub(k)) | sticky,
        )
    } else {
        cold_path();
        (0, jam64(h, k.wrapping_sub(64)) | (l != 0) as u64)
    }
}

/// `v` shifted right by `k`, at most 63 (`v < 2^63`, so from 63 on only the
/// sticky bit is left), the bits shifted out ORed into the last bit: the
/// sticky bit is `((v mod 2^k) + 2^k - 1) >> k`.
#[inline(always)]
fn jam64(v: u64, k: u64) -> u64 {
    let k = k.min(63) as u32;
    let mask = 1u64.wrapping_shl(k).wrapping_sub(1);
    v.wrapping_shr(k) | (v & mask).wrapping_add(mask).wrapping_shr(k)
}
