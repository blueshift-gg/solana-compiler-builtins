use super::minmax::{is_nan, pick_lt};

/// IEEE 754-2019 `maximumNumber`: the greater operand (`-0 < +0`); a NaN
/// operand is ignored unless both are NaN, which gives the quiet NaN
/// `f64::NAN`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fmaximum_num(a: f64, b: f64) -> f64 {
    let (x, y) = (a.to_bits(), b.to_bits());
    if is_nan(x) {
        return if is_nan(y) { f64::NAN } else { b };
    }
    if is_nan(y) {
        return a;
    }
    pick_lt(y, x, a, b)
}
