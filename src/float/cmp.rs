/// The three-way comparison shared by the f64 comparison builtins, as in
/// compiler-builtins' `cmp`: `-1`, `0`, `1` for `a < b`, `a == b` (`+0 == -0`),
/// `a > b`, and `unordered` if either operand is NaN.
#[inline(always)]
fn cmp_f64(a: f64, b: f64, unordered: i64) -> i64 {
    let sign_bit: u64 = 1u64 << 63;
    let abs_mask: u64 = sign_bit - 1;
    let exponent_mask: u64 = 0x7FF0_0000_0000_0000;
    let inf_rep: u64 = exponent_mask;

    let a_rep = a.to_bits();
    let b_rep = b.to_bits();
    let a_abs = a_rep & abs_mask;
    let b_abs = b_rep & abs_mask;

    if a_abs > inf_rep || b_abs > inf_rep {
        return unordered;
    }

    if (a_abs | b_abs) == 0 {
        return 0;
    }

    let a_srep = a_rep as i64;
    let b_srep = b_rep as i64;

    if (a_srep & b_srep) >= 0 {
        if a_srep < b_srep {
            -1
        } else if a_srep == b_srep {
            0
        } else {
            1
        }
    } else {
        if a_srep > b_srep {
            -1
        } else if a_srep == b_srep {
            0
        } else {
            1
        }
    }
}

/// `__gedf2`, `__gtdf2`: unordered is `-1` (`to_gt_ge_cmp_result`).
#[inline]
pub(crate) fn cmp_f64_gt_ge(a: f64, b: f64) -> i64 {
    cmp_f64(a, b, -1)
}

/// `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2`: unordered is `1`
/// (`to_default_cmp_result`).
#[inline]
pub(crate) fn cmp_f64_le(a: f64, b: f64) -> i64 {
    cmp_f64(a, b, 1)
}

/// `__unorddf2`: `1` if either operand is NaN, else `0`.
#[inline]
pub(crate) fn unord_f64(a: f64, b: f64) -> i64 {
    let abs_mask: u64 = (1u64 << 63) - 1;
    let inf_rep: u64 = 0x7FF0_0000_0000_0000;
    ((a.to_bits() & abs_mask) > inf_rep || (b.to_bits() & abs_mask) > inf_rep) as i64
}
