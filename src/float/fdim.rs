use super::adddf3::__adddf3;
use super::minmax::is_nan;

/// C's `fdim`: `a - b` if `a > b`, `+0` if `a <= b`, the quiet NaN
/// `f64::NAN` if either operand is NaN.
///
/// `a > b` is tested on the signed bit patterns as in `minmax::pick_lt`, but
/// strictly: `b <s a` with `a` nonnegative (`+0, -0` passes, and its
/// difference is `+0` too), or `a <s b` with `b` negative. The subtraction
/// is `__adddf3` with `b`'s sign flipped, as in `__subdf3`, without
/// `__subdf3`'s own call level.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn fdim(a: f64, b: f64) -> f64 {
    let (x, y) = (a.to_bits(), b.to_bits());
    if is_nan(x) || is_nan(y) {
        return f64::NAN;
    }
    let (p, q) = (x as i64, y as i64);
    let gt = if q < p { p > -1 } else { p < q && q < 0 };
    if gt {
        return __adddf3(a, f64::from_bits(y ^ (1u64 << 63)));
    }
    0.0
}
