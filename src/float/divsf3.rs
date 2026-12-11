use core::hint::cold_path;

/// `a / b` in f32, rounded to nearest, ties to even: subnormal operands and
/// results, overflow to `±∞`, `x / ±0 = ±∞` for a nonzero `x`, signed zeros.
/// Every NaN result is the quiet NaN `f32::NAN` (`0x7FC0_0000`): a NaN
/// operand, `0 / 0` and `∞ / ∞`. Only the low half of each argument register
/// is read, and the result is the `f32`'s bits, zero-extended (callers take a
/// softened `float` libcall result as `zeroext`, which an `f32` return type
/// would not promise), so the function returns `u64`.
///
/// Both significands, normalized to `[2^23, 2^24)` (a subnormal one by a
/// binary search, [`divsf_normalize`]) as `n` and `d`, `n` doubled when below
/// `d`, give the 25-bit quotient `q = ⌊n · 2^24 / d⌋` in `[2^24, 2^25)` from
/// one native division. A normal result is `q` rounded off by one bit,
/// `(q + 1) >> 1`: a quotient of two 24-bit significands is never a tie at
/// that bit (`q` odd with `n · 2^24 = q · d` needs `2^24 | d`), so a set
/// round bit always rounds up. The significand's implicit bit carries one
/// into the exponent field `e = E_a - E_b + 126` (one less when `n` was
/// doubled). A subnormal result rounds `q` off by more bits, with the
/// remainder as sticky bit, since ties occur there.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __divsf3(a: f32, b: f32) -> u64 {
    const INF: u64 = 0x7F80_0000;
    const IMPLICIT: u64 = 1 << 23;
    let a = a.to_bits() as u64;
    let b = b.to_bits() as u64;
    let sign = (a ^ b) & 0x8000_0000;
    // The exponent fields in place, minus one: below `254 << 23` exactly
    // for a normal operand.
    let mut xa = (a & INF).wrapping_sub(IMPLICIT);
    let mut xb = (b & INF).wrapping_sub(IMPLICIT);
    let mut n = (a | IMPLICIT) & 0xFF_FFFF;
    let mut d = (b | IMPLICIT) & 0xFF_FFFF;
    if xa > (254 << 23) - 1 || xb > (254 << 23) - 1 {
        // A zero, subnormal, infinite or NaN operand.
        cold_path();
        // `|a|` and `|b|`, rebuilt from the fields (so that `a` and `b` need
        // not stay live): `xa + n = (a & INF) + (a & (IMPLICIT - 1))`.
        let a_abs = xa.wrapping_add(n);
        let b_abs = xb.wrapping_add(d);
        if a_abs.wrapping_sub(1) > INF - 2 {
            return divsf_special(a_abs, b_abs, sign);
        }
        if b_abs.wrapping_sub(1) > INF - 2 {
            return divsf_special(a_abs, b_abs, sign);
        }
        // Both finite and nonzero, at least one subnormal.
        if a_abs < IMPLICIT {
            (n, xa) = divsf_normalize(a_abs);
        }
        if b_abs < IMPLICIT {
            (d, xb) = divsf_normalize(b_abs);
        }
    }
    if n < d {
        cold_path();
        n <<= 1;
        xb = xb.wrapping_add(IMPLICIT);
    }
    // The result's exponent field minus one, in place.
    let e = xa.wrapping_sub(xb).wrapping_add(126 << 23);
    let q = (n << 24) / d;
    if e > (254 << 23) - 1 {
        cold_path();
        return divsf_tiny_or_huge(q, d, e, sign);
    }
    sign | e.wrapping_add(q.wrapping_add(1) >> 1)
}

/// The quotient of a zero, infinite or NaN operand (`a_abs`, `b_abs`: the
/// operands without their sign bits).
#[inline(always)]
fn divsf_special(a_abs: u64, b_abs: u64, sign: u64) -> u64 {
    const INF: u64 = 0x7F80_0000;
    const NAN: u64 = 0x7FC0_0000;
    if a_abs > INF || b_abs > INF {
        return NAN;
    }
    if a_abs == INF {
        return if b_abs == INF { NAN } else { sign | INF };
    }
    if b_abs == INF {
        return sign;
    }
    if a_abs == 0 {
        return if b_abs == 0 { NAN } else { sign };
    }
    // `b` is zero.
    sign | INF
}

/// A result outside the normal range: `e` (wrapping) is the exponent field
/// minus one, in place, and `q = ⌊n · 2^24 / d⌋` in `[2^24, 2^25)`.
#[inline(always)]
fn divsf_tiny_or_huge(q: u64, d: u64, e: u64, sign: u64) -> u64 {
    // `t = 1 - (e >> 23)`: negative for an overflow (`e >> 23` at least
    // 254), else at least 2 (`e >> 23` at most -1), and the result is
    // `q / 2^t` units of `2^-149`, subnormal or zero. From `t = 26` it is
    // below half a unit (`q < 2^25`).
    let t = 1u64.wrapping_sub(((e as i64) >> 23) as u64);
    if (t as i64) < 0 {
        return sign | 0x7F80_0000;
    }
    if t > 25 {
        return sign;
    }
    // `2q` plus the sticky bit, rounded off by `t + 1` bits to nearest, ties
    // to even: add `2^t - 1` and the kept lsb. The remainder
    // `n · 2^24 - q · d` is in `[0, d)`, `d < 2^24`, so it is zero exactly
    // when `q · d` is a multiple of `2^24`. A carry to `2^23` gives the
    // smallest normal.
    let w = (q << 1) | (q.wrapping_mul(d) & 0xFF_FFFF != 0) as u64;
    let t = t as u32;
    let lsb = unsafe { w.unchecked_shr(t.wrapping_add(1)) } & 1;
    let half = unsafe { 1u64.unchecked_shl(t) }.wrapping_sub(1);
    sign | unsafe {
        w.wrapping_add(half)
            .wrapping_add(lsb)
            .unchecked_shr(t.wrapping_add(1))
    }
}

/// A subnormal significand `0 < m < 2^23` normalized to `[2^23, 2^24)` by a
/// binary search, `m << k`, and `-k << 23` (wrapping), the exponent field
/// minus one of the same value.
#[inline(always)]
fn divsf_normalize(mut m: u64) -> (u64, u64) {
    let mut x = 0u64;
    if m < 1 << 8 {
        cold_path();
        m <<= 16;
        x = x.wrapping_sub(16 << 23);
    }
    if m < 1 << 16 {
        cold_path();
        m <<= 8;
        x = x.wrapping_sub(8 << 23);
    }
    if m < 1 << 20 {
        cold_path();
        m <<= 4;
        x = x.wrapping_sub(4 << 23);
    }
    if m < 1 << 22 {
        cold_path();
        m <<= 2;
        x = x.wrapping_sub(2 << 23);
    }
    if m < 1 << 23 {
        cold_path();
        m <<= 1;
        x = x.wrapping_sub(1 << 23);
    }
    (m, x)
}
