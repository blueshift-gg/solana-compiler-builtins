use core::hint::cold_path;

const INF: u64 = 0x7F80_0000;
const QNAN: u64 = 0x7FC0_0000;
const FRAC: u32 = 0x7F_FFFF;
const IMPLICIT: u32 = 1 << 23;

/// `x · y + z` in f32, computed exactly and rounded once to nearest, ties to
/// even (IEEE 754-2019 `fusedMultiplyAdd`). Only the low half of each
/// argument register is read, and the result is the `f32`'s bits,
/// zero-extended (see `sqrtf`): a NaN result is the quiet NaN `f32::NAN`.
///
/// A finite operand is its significand `m` (with the implicit bit, or the
/// fraction of a subnormal or zero) times `2^(e - 150)`, `e` its biased
/// exponent (1 for a subnormal or zero). The product's significand
/// `m_x · m_y` and `z`'s are placed at `p = (m_x · m_y) << 13` and
/// `q = m_z << 37`, both below `2^61`, with the exponents of their last bits.
/// The one with the smaller exponent is shifted right by the difference
/// ([`jam`]), the bits shifted out ORed into its last bit (a sticky bit). The
/// sum or difference `s` is then the exact value, its last bit made odd where
/// bits were lost; it rounds alike as long as the rounding point is at least
/// two places above that bit, which holds as bits are lost only when
/// `s ≥ 2^35` or when its last bit lies below `2^-151`. `s` is normalized to
/// `[2^61, 2^62)` and rounded once: 38 bits for a normal result, more for a
/// subnormal one.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fmaf(x: f32, y: f32, z: f32) -> u64 {
    let (a, b, c) = (x.to_bits(), y.to_bits(), z.to_bits());
    let mut ea = (a >> 23 & 0xFF) as u64;
    let mut eb = (b >> 23 & 0xFF) as u64;
    let mut ec = (c >> 23 & 0xFF) as u64;
    let sp = ((a ^ b) & 1 << 31) as u64;
    let sc = (c & 1 << 31) as u64;
    let (ma, mb, mc);
    if ea.wrapping_sub(1) > 253 || eb.wrapping_sub(1) > 253 || ec.wrapping_sub(1) > 253 {
        cold_path();
        let (aa, ab, ac) = (
            (a & 0x7FFF_FFFF) as u64,
            (b & 0x7FFF_FFFF) as u64,
            (c & 0x7FFF_FFFF) as u64,
        );
        if aa > INF || ab > INF || ac > INF {
            return QNAN;
        }
        if aa == INF || ab == INF {
            // An infinite product, unless the other factor is zero.
            if aa == 0 || ab == 0 || (ac == INF && sc != sp) {
                return QNAN;
            }
            return INF | sp;
        }
        if ac == INF {
            return c as u64;
        }
        if aa == 0 || ab == 0 {
            // An exact zero product: `z`, or `-0` for two negative zeros.
            if ac == 0 {
                return sp & sc;
            }
            return c as u64;
        }
        // A subnormal or zero operand: its fraction at exponent 1.
        (ma, ea) = unpack(a, ea);
        (mb, eb) = unpack(b, eb);
        (mc, ec) = unpack(c, ec);
    } else {
        ma = ((a & FRAC) | IMPLICIT) as u64;
        mb = ((b & FRAC) | IMPLICIT) as u64;
        mc = ((c & FRAC) | IMPLICIT) as u64;
    }
    // `x · y = (ma · mb) · 2^(ea + eb - 300)`, `z = mc · 2^(ec - 150)`.
    let mut p = ma.wrapping_mul(mb) << 13;
    let mut q = mc << 37;
    let pe = ea.wrapping_add(eb).wrapping_sub(313);
    let qe = ec.wrapping_sub(187);
    let d = pe.wrapping_sub(qe) as i64;
    let e = if d >= 0 {
        q = jam(q, d as u64);
        pe
    } else {
        p = jam(p, d.wrapping_neg() as u64);
        qe
    };
    let mut sign = sp;
    let mut s = if sp == sc {
        p.wrapping_add(q)
    } else {
        let s = p.wrapping_sub(q);
        if (s as i64) < 0 {
            sign = sc;
            s.wrapping_neg()
        } else {
            s
        }
    };
    if s == 0 {
        // An exact cancellation: `+0`.
        return 0;
    }
    // Normalize `s` to `[2^61, 2^62)`: `be` is the biased exponent of the
    // result.
    let mut be = e.wrapping_add(188);
    if s < 1 << 59 {
        // A cancellation (only `|d| ≤ 1` cancels more than one bit).
        cold_path();
        if s < 1 << 31 {
            cold_path();
            s <<= 31;
            be = be.wrapping_sub(31);
        }
        if s < 1 << 47 {
            cold_path();
            s <<= 15;
            be = be.wrapping_sub(15);
        }
        if s < 1 << 54 {
            cold_path();
            s <<= 8;
            be = be.wrapping_sub(8);
        }
        if s < 1 << 58 {
            cold_path();
            s <<= 4;
            be = be.wrapping_sub(4);
        }
    }
    if s < 1 << 60 {
        cold_path();
        s <<= 2;
        be = be.wrapping_sub(2);
    }
    if s < 1 << 61 {
        cold_path();
        s <<= 1;
        be = be.wrapping_sub(1);
    }
    if be.wrapping_sub(1) < 254 {
        let r = s.wrapping_add((1 << 37) - 1).wrapping_add((s >> 38) & 1) >> 38;
        return (be.wrapping_sub(1) << 23).wrapping_add(r) | sign;
    }
    if (be as i64) > 0 {
        return INF | sign;
    }
    // A subnormal result (or zero): round off `39 - be` bits, at most 63 (`s`
    // is below `2^62`, so from 63 bits on it rounds to zero).
    let k = 39u64.wrapping_sub(be).min(63) as u32;
    let half = (1u64.wrapping_shl(k) >> 1).wrapping_sub(1);
    let r = s
        .wrapping_add(half)
        .wrapping_add(s.wrapping_shr(k) & 1)
        .wrapping_shr(k);
    r | sign
}

/// The significand and exponent of the finite f32 `a` with biased exponent
/// `e < 255`: `(f + 2^23, e)` for a normal one, `(f, 1)` for a subnormal one or
/// zero, `f` the fraction. Without a branch: `t = (e + 255) >> 8` is 1 for a
/// normal one and 0 otherwise.
#[inline(always)]
fn unpack(a: u32, e: u64) -> (u64, u64) {
    let t = e.wrapping_add(255) >> 8;
    (
        (a & FRAC) as u64 | t << 23,
        e.wrapping_add(1).wrapping_sub(t),
    )
}

/// `v` shifted right by `k`, at most 63 (`v < 2^63`, so from 63 on only the
/// sticky bit is left), the bits shifted out ORed into the last bit: the
/// sticky bit is `((v mod 2^k) + 2^k - 1) >> k`.
#[inline(always)]
fn jam(v: u64, k: u64) -> u64 {
    let k = k.min(63) as u32;
    let mask = 1u64.wrapping_shl(k).wrapping_sub(1);
    v.wrapping_shr(k) | ((v & mask).wrapping_add(mask) >> k)
}
