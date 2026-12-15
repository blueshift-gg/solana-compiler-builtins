use super::cmp::unord_f64;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __unorddf2(a: f64, b: f64) -> i64 {
    unord_f64(a, b)
}
