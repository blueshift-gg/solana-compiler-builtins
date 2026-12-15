use super::minmax::{is_nan, pick_lt};

/// IEEE 754-2019 `maximum`: the greater operand (`-0 < +0`); the quiet NaN
/// `f64::NAN` if either operand is NaN.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fmaximum(a: f64, b: f64) -> f64 {
    let (x, y) = (a.to_bits(), b.to_bits());
    if is_nan(x) || is_nan(y) {
        return f64::NAN;
    }
    pick_lt(y, x, a, b)
}
