use super::addsf3::__addsf3;

/// f32 subtraction: `a + (-b)`, the sign bit of `b`'s low half flipped. Only
/// the low 32 bits of the argument registers are read; the result is
/// zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __subsf3(a: f32, b: f32) -> u64 {
    __addsf3(a, f32::from_bits(b.to_bits() ^ (1 << 31)))
}
