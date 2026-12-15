use super::cmp::cmp_f64_gt_ge;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __gtdf2(a: f64, b: f64) -> i64 {
    cmp_f64_gt_ge(a, b)
}
