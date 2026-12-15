use super::minmaxf::{hi, is_nan, lo, pick_lt, NAN};

/// IEEE 754-2019 `minimum` on f32: the lesser operand (`-0 < +0`); the quiet
/// NaN `f32::NAN` if either operand is NaN.
/// The result is the f32 register, zero-extended (see `minmaxf`).
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fminimumf(a: f32, b: f32) -> u64 {
    let (p, q) = (hi(a), hi(b));
    if is_nan(p) || is_nan(q) {
        return NAN;
    }
    lo(pick_lt(p, q, p, q))
}
