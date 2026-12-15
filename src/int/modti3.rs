use super::divti3::neg;
use super::umodti3::__umodti3;

/**
 * i128 remainder of the division truncating toward zero, with the dividend's sign: the proved
 * `__umodti3` on the magnitudes, then the remainder negated when `a` is negative
 *
 * `b == 0` gives `a` and `i128::MIN % -1` gives 0, safe Rust never gets here with either because
 * `%` checks both first
 **/
#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn __modti3(a: i128, b: i128) -> i128 {
    let n = if a < 0 { neg(a as u128) } else { a as u128 };
    let d = if b < 0 { neg(b as u128) } else { b as u128 };
    let r = unsafe { __umodti3(n, d) };
    if (a >> 64) as i64 >= 0 {
        r as i128
    } else {
        neg(r) as i128
    }
}
