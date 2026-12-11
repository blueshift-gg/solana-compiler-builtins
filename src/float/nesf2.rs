use super::cmpsf::cmp_f32_le;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __nesf2(a: f32, b: f32) -> i64 {
    cmp_f32_le(a, b)
}
