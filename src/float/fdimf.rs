use super::addsf3::__addsf3;

/// C's `fdimf`: `a - b` if `a > b`, `+0` if `a <= b`, the quiet NaN
/// `f32::NAN` if either operand is NaN. Only the low 32 bits of the argument
/// registers are read; the result is zero-extended.
///
/// The operands are taken as `bits << 32` (the high half of a `u64`, whose
/// signed order is the `i32` order of the pattern). For `a` nonnegative,
/// `a > b` is `p >s q` (`+0, -0` passes, and its difference is `+0` too);
/// for `a` negative it is `p <u q`: `b` is negative too and of larger
/// magnitude. Both paths reach the call in the same number of instructions.
/// The subtraction is `__addsf3` with `b`'s sign flipped, as in `__subsf3`,
/// without `__subsf3`'s own call level.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fdimf(a: f32, b: f32) -> u64 {
    let p = (a.to_bits() as u64) << 32;
    let q = (b.to_bits() as u64) << 32;
    if p << 1 > 0xFF00_0000_0000_0000 || q << 1 > 0xFF00_0000_0000_0000 {
        return 0x7FC0_0000;
    }
    if p as i64 > -1 {
        if p as i64 > q as i64 {
            return __addsf3(a, f32::from_bits(b.to_bits() ^ (1 << 31)));
        }
        return 0;
    }
    if p < q {
        return __addsf3(a, f32::from_bits(b.to_bits() ^ (1 << 31)));
    }
    0
}
