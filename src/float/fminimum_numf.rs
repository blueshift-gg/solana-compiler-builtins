use super::minmaxf::{hi, is_nan, lo, pick_lt, NAN};

/// IEEE 754-2019 `minimumNumber` on f32: the lesser operand (`-0 < +0`); a
/// NaN operand is ignored unless both are NaN, which gives the quiet NaN
/// `f32::NAN`.
/// The result is the f32 register, zero-extended (see `minmaxf`).
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fminimum_numf(a: f32, b: f32) -> u64 {
    let (p, q) = (hi(a), hi(b));
    if is_nan(p) {
        return if is_nan(q) { NAN } else { lo(q) };
    }
    if is_nan(q) {
        return lo(p);
    }
    lo(pick_lt(p, q, p, q))
}
