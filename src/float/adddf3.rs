use super::common::normalize_f64;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __adddf3(a: f64, b: f64) -> f64 {
    let one: u64 = 1;
    let zero: u64 = 0;
    let bits: u64 = 64;
    let significand_bits: u32 = 52;
    let max_exponent: u64 = 0x7ff;

    let implicit_bit: u64 = 1u64 << 52;
    let significand_mask: u64 = implicit_bit - 1;
    let sign_bit: u64 = 1u64 << 63;
    let abs_mask: u64 = sign_bit - one;
    let exponent_mask: u64 = max_exponent << significand_bits;
    let inf_rep: u64 = exponent_mask;
    let quiet_bit: u64 = implicit_bit >> 1;
    let qnan_rep: u64 = exponent_mask | quiet_bit;

    let mut a_rep = a.to_bits();
    let mut b_rep = b.to_bits();
    let a_abs = a_rep & abs_mask;
    let b_abs = b_rep & abs_mask;

    if a_abs.wrapping_sub(one) >= inf_rep - one || b_abs.wrapping_sub(one) >= inf_rep - one {
        if a_abs > inf_rep {
            return f64::from_bits(a_abs | quiet_bit);
        }
        if b_abs > inf_rep {
            return f64::from_bits(b_abs | quiet_bit);
        }
        if a_abs == inf_rep {
            if (a.to_bits() ^ b.to_bits()) == sign_bit {
                return f64::from_bits(qnan_rep);
            } else {
                return a;
            }
        }
        if b_abs == inf_rep {
            return b;
        }
        if a_abs == zero {
            if b_abs == zero {
                return f64::from_bits(a.to_bits() & b.to_bits());
            } else {
                return b;
            }
        }
        if b_abs == zero {
            return a;
        }
    }

    if b_abs > a_abs {
        let tmp = a_rep;
        a_rep = b_rep;
        b_rep = tmp;
    }

    let mut a_exponent: i32 = ((a_rep & exponent_mask) >> significand_bits) as i32;
    let mut b_exponent: i32 = ((b_rep & exponent_mask) >> significand_bits) as i32;
    let mut a_significand = a_rep & significand_mask;
    let mut b_significand = b_rep & significand_mask;

    if a_exponent == 0 {
        let (e, s) = normalize_f64(a_significand);
        a_exponent = e;
        a_significand = s;
    }
    if b_exponent == 0 {
        let (e, s) = normalize_f64(b_significand);
        b_exponent = e;
        b_significand = s;
    }

    let result_sign = a_rep & sign_bit;
    let subtraction = ((a_rep ^ b_rep) & sign_bit) != zero;

    a_significand = (a_significand | implicit_bit) << 3;
    b_significand = (b_significand | implicit_bit) << 3;

    let align: u64 = a_exponent.wrapping_sub(b_exponent) as u64;
    if align != 0 {
        if align < bits {
            let sticky = (b_significand.wrapping_shl(bits.wrapping_sub(align) as u32) != 0) as u64;
            b_significand = b_significand.wrapping_shr(align as u32) | sticky;
        } else {
            b_significand = one;
        }
    }
    if subtraction {
        a_significand = a_significand.wrapping_sub(b_significand);
        if a_significand == 0 {
            return f64::from_bits(0);
        }
        if a_significand < implicit_bit << 3 {
            let shift = (a_significand.leading_zeros() as i32)
                .wrapping_sub((implicit_bit << 3).leading_zeros() as i32);
            a_significand = a_significand.wrapping_shl(shift as u32);
            a_exponent = a_exponent.wrapping_sub(shift);
        }
    } else {
        a_significand = a_significand.wrapping_add(b_significand);
        if a_significand & (implicit_bit << 4) != 0 {
            let sticky = (a_significand & one != 0) as u64;
            a_significand = (a_significand >> 1) | sticky;
            a_exponent = a_exponent.wrapping_add(1);
        }
    }

    if a_exponent >= max_exponent as i32 {
        return f64::from_bits(inf_rep | result_sign);
    }

    if a_exponent <= 0 {
        let shift = 1i32.wrapping_sub(a_exponent) as u64;
        let sticky = (a_significand.wrapping_shl(bits.wrapping_sub(shift) as u32) != 0) as u64;
        a_significand = a_significand.wrapping_shr(shift as u32) | sticky;
        a_exponent = 0;
    }

    let round_guard_sticky: u64 = a_significand & 0x7;
    let mut result = (a_significand >> 3) & significand_mask;
    result |= (a_exponent as u64) << significand_bits;
    result |= result_sign;

    // One return per rounding branch: assigning `result` in each lets LLVM merge them into a
    // longer select chain.
    if round_guard_sticky > 0x4 {
        return f64::from_bits(result.wrapping_add(one));
    }
    if round_guard_sticky == 0x4 {
        return f64::from_bits(result.wrapping_add(result & one));
    }

    f64::from_bits(result)
}
