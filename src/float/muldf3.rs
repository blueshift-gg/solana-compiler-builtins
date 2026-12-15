use super::common::{normalize_f64, widen_mul_u64};

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __muldf3(a: f64, b: f64) -> f64 {
    let one: u64 = 1;
    let zero: u64 = 0;
    let bits: u32 = 64;
    let significand_bits: u32 = 52;
    let max_exponent: u64 = 0x7ff;
    let exponent_bias: u64 = 1023;

    let implicit_bit: u64 = 1u64 << 52;
    let significand_mask: u64 = implicit_bit - 1;
    let sign_bit: u64 = 1u64 << 63;
    let abs_mask: u64 = sign_bit - one;
    let exponent_mask: u64 = max_exponent << significand_bits;
    let inf_rep: u64 = exponent_mask;
    let quiet_bit: u64 = implicit_bit >> 1;
    let qnan_rep: u64 = exponent_mask | quiet_bit;
    let exponent_bits: u32 = 11;

    let a_rep = a.to_bits();
    let b_rep = b.to_bits();

    let a_exponent = (a_rep >> significand_bits) & max_exponent;
    let b_exponent = (b_rep >> significand_bits) & max_exponent;
    let product_sign = (a_rep ^ b_rep) & sign_bit;

    let mut a_significand = a_rep & significand_mask;
    let mut b_significand = b_rep & significand_mask;
    let mut scale: i32 = 0;

    if a_exponent.wrapping_sub(one) >= max_exponent - 1
        || b_exponent.wrapping_sub(one) >= max_exponent - 1
    {
        let a_abs = a_rep & abs_mask;
        let b_abs = b_rep & abs_mask;

        if a_abs > inf_rep {
            return f64::from_bits(a_rep | quiet_bit);
        }
        if b_abs > inf_rep {
            return f64::from_bits(b_rep | quiet_bit);
        }
        if a_abs == inf_rep {
            if b_abs != zero {
                return f64::from_bits(a_abs | product_sign);
            } else {
                return f64::from_bits(qnan_rep);
            }
        }
        if b_abs == inf_rep {
            if a_abs != zero {
                return f64::from_bits(b_abs | product_sign);
            } else {
                return f64::from_bits(qnan_rep);
            }
        }
        if a_abs == zero {
            return f64::from_bits(product_sign);
        }
        if b_abs == zero {
            return f64::from_bits(product_sign);
        }
        if a_abs < implicit_bit {
            let (e, s) = normalize_f64(a_significand);
            scale += e;
            a_significand = s;
        }
        if b_abs < implicit_bit {
            let (e, s) = normalize_f64(b_significand);
            scale += e;
            b_significand = s;
        }
    }

    a_significand |= implicit_bit;
    b_significand |= implicit_bit;

    let (mut product_low, mut product_high) =
        widen_mul_u64(a_significand, b_significand << exponent_bits);

    let a_exponent_i32 = a_exponent as i32;
    let b_exponent_i32 = b_exponent as i32;
    let mut product_exponent: i32 = a_exponent_i32
        .wrapping_add(b_exponent_i32)
        .wrapping_add(scale)
        .wrapping_sub(exponent_bias as i32);

    if (product_high & implicit_bit) != zero {
        product_exponent = product_exponent.wrapping_add(1);
    } else {
        product_high = (product_high << 1) | (product_low >> (bits - 1));
        product_low <<= 1;
    }

    if product_exponent >= max_exponent as i32 {
        return f64::from_bits(inf_rep | product_sign);
    }

    if product_exponent <= 0 {
        let shift = (1 - product_exponent) as u32;
        if shift >= bits {
            return f64::from_bits(product_sign);
        }
        let sticky = (product_low << (bits - shift)) != 0;
        product_low = (product_high << (bits - shift)) | (product_low >> shift) | (sticky as u64);
        product_high >>= shift;
    } else {
        product_high &= significand_mask;
        product_high |= (product_exponent as u64) << significand_bits;
    }

    product_high |= product_sign;

    if product_low > sign_bit {
        product_high += one;
    }
    if product_low == sign_bit {
        product_high += product_high & one;
    }

    f64::from_bits(product_high)
}
