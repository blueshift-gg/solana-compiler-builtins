use super::common::normalize_f64;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __divdf3(a: f64, b: f64) -> f64 {
    const SIGNIFICAND_BITS: u32 = 52;
    const IMPLICIT_BIT: u64 = 1u64 << SIGNIFICAND_BITS;
    const SIGNIFICAND_MASK: u64 = IMPLICIT_BIT - 1;
    const SIGN_BIT: u64 = 1u64 << 63;
    const EXPONENT_MASK: u64 = 0x7ff0_0000_0000_0000;
    const INFINITY: u64 = EXPONENT_MASK;
    const QUIET_BIT: u64 = IMPLICIT_BIT >> 1;
    const QUIET_NAN: u64 = INFINITY | QUIET_BIT;

    let a_rep = a.to_bits();
    let b_rep = b.to_bits();
    let a_abs = a_rep & !SIGN_BIT;
    let b_abs = b_rep & !SIGN_BIT;
    let sign = (a_rep ^ b_rep) & SIGN_BIT;

    if a_abs > INFINITY {
        return f64::from_bits(a_rep | QUIET_BIT);
    }
    if b_abs > INFINITY {
        return f64::from_bits(b_rep | QUIET_BIT);
    }
    if a_abs == INFINITY {
        return f64::from_bits(if b_abs == INFINITY {
            QUIET_NAN
        } else {
            INFINITY | sign
        });
    }
    if b_abs == INFINITY {
        return f64::from_bits(sign);
    }
    if a_abs == 0 {
        return f64::from_bits(if b_abs == 0 { QUIET_NAN } else { sign });
    }
    if b_abs == 0 {
        return f64::from_bits(INFINITY | sign);
    }

    let mut a_exponent = (a_rep >> SIGNIFICAND_BITS) as i32 & 0x7ff;
    let mut b_exponent = (b_rep >> SIGNIFICAND_BITS) as i32 & 0x7ff;
    let mut numerator = a_rep & SIGNIFICAND_MASK;
    let mut denominator = b_rep & SIGNIFICAND_MASK;
    if a_exponent == 0 {
        let (adjustment, significand) = normalize_f64(numerator);
        a_exponent = adjustment;
        numerator = significand;
    }
    if b_exponent == 0 {
        let (adjustment, significand) = normalize_f64(denominator);
        b_exponent = adjustment;
        denominator = significand;
    }
    numerator |= IMPLICIT_BIT;
    denominator |= IMPLICIT_BIT;
    let mut exponent = a_exponent - b_exponent + 1023;

    // Long division in two native `udiv` steps by a rounded-up 32-bit
    // divisor, with an exact residual between them and one correction at the
    // end. Dividing by the 32 leading bits of the divisor, rounded up, gives
    // about 30 quotient bits per `udiv` and never overestimates; the exact
    // residual absorbs the error.
    //
    // With N = `numerator` in [D, 2D), D = `denominator` in [2^52, 2^53) and
    // d = (D >> 21) + 1 in (2^31, 2^32], let U = d * 2^21, so that
    // D < U <= D + 2^21:
    // - Step 1: `q1 = (N << 8) / d = floor(N * 2^29 / U)` (N << 8 < 2^62).
    //   With T1 = N * 2^29 / D: q1 <= T1, and
    //   T1 - N * 2^29 / U = N * 2^29 * (U - D) / (D * U) < 2 * 2^50 / 2^52
    //   = 1/2, so 0 <= T1 - q1 < 3/2. Hence `r1 = N * 2^29 - q1 * D` is in
    //   [0, 3D/2), below 2^54, and exact in wrapping u64 arithmetic.
    // - Step 2: `q2 = (r1 << 4) / d = floor(r1 * 2^25 / U)` (r1 << 4 <
    //   2^58). With T2 = r1 * 2^25 / D: q2 <= T2 and
    //   T2 - q2 < (3/2) * 2^25 * 2^21 / U + 1 < 1 + 2^-5, so q2 is
    //   floor(T2) or one less.
    // - `quotient = q1 * 2^25 + q2` is therefore Q = floor(N * 2^54 / D) or
    //   Q - 1, and `remainder = r1 * 2^25 - q2 * D` (wrapping; the true value
    //   is in [0, 2D)) is the matching residual. One conditional step gives Q
    //   in [2^54, 2^55) and the exact remainder N * 2^54 mod D for the
    //   sticky bit, as the rounding below expects.
    if numerator < denominator {
        numerator <<= 1;
        exponent -= 1;
    }
    let d = (denominator >> 21) + 1;
    let q1 = (numerator << 8) / d;
    let r1 = (numerator << 29).wrapping_sub(q1.wrapping_mul(denominator));
    let q2 = (r1 << 4) / d;
    let mut quotient = (q1 << 25) + q2;
    let mut remainder = (r1 << 25).wrapping_sub(q2.wrapping_mul(denominator));
    if remainder >= denominator {
        quotient += 1;
        remainder -= denominator;
    }

    let shift = if exponent > 0 {
        2
    } else {
        2 + (1 - exponent) as u32
    };
    if shift >= 64 {
        return f64::from_bits(sign);
    }
    let mut significand = quotient >> shift;
    let discarded = quotient & ((1u64 << shift) - 1);
    let halfway = 1u64 << (shift - 1);
    if discarded > halfway || (discarded == halfway && (remainder != 0 || significand & 1 != 0)) {
        significand += 1;
    }

    // `significand` includes the implicit bit. Adding it to
    // `(exponent - 1) << 52` (0 when subnormal) packs both, and a subnormal
    // result that rounds up to 2^52 becomes `MIN_POSITIVE` through the carry
    // into the exponent field. The same addition would also absorb a normal
    // significand rounding up to 2^53 (and, from exponent 0x7fe, to
    // infinity), but for division that cannot occur: Q <= 2^55 - 3, so a
    // normal significand is at most 2^53 - 1 after rounding.
    if exponent >= 0x7ff {
        return f64::from_bits(INFINITY | sign);
    }
    let exponent_bits = if exponent > 0 {
        ((exponent - 1) as u64) << SIGNIFICAND_BITS
    } else {
        0
    };
    f64::from_bits(sign | (exponent_bits + significand))
}
