/// The three-way comparison shared by the f32 comparison builtins, as in
/// compiler-builtins' `cmp`: `-1`, `0`, `1` for `a < b`, `a == b` (`+0 == -0`),
/// `a > b`, and `unordered` if either operand is NaN.
#[inline(always)]
fn cmp_f32(a: f32, b: f32, unordered: i64) -> i64 {
    let abs_mask: u32 = 0x7FFF_FFFF;
    let inf_rep: u32 = 0x7F80_0000;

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

    // The bits in the high half of an `i64`: its sign and order are those of
    // the `i32` bit pattern, without a sign extension.
    let a_srep = ((a_rep as u64) << 32) as i64;
    let b_srep = ((b_rep as u64) << 32) as i64;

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

/// `__gesf2`, `__gtsf2`: unordered is `-1` (`to_gt_ge_cmp_result`).
#[inline]
pub(crate) fn cmp_f32_gt_ge(a: f32, b: f32) -> i64 {
    cmp_f32(a, b, -1)
}

/// `__lesf2`, `__ltsf2`, `__eqsf2`, `__nesf2`: unordered is `1`
/// (`to_default_cmp_result`).
#[inline]
pub(crate) fn cmp_f32_le(a: f32, b: f32) -> i64 {
    cmp_f32(a, b, 1)
}

/// `__unordsf2`: `1` if either operand is NaN, else `0`.
#[inline]
pub(crate) fn unord_f32(a: f32, b: f32) -> i64 {
    let abs_mask: u32 = 0x7FFF_FFFF;
    let inf_rep: u32 = 0x7F80_0000;
    ((a.to_bits() & abs_mask) > inf_rep || (b.to_bits() & abs_mask) > inf_rep) as i64
}
