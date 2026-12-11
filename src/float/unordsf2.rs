use super::cmpsf::unord_f32;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __unordsf2(a: f32, b: f32) -> i64 {
    unord_f32(a, b)
}
