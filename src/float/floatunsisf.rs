use super::f32conv::u32_bits;

/// u32 to f32, round to nearest, ties to even. Only the low 32 bits of the
/// argument register are read; the result is zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatunsisf(i: u32) -> u64 {
    u32_bits(i as u64, 0) as u32 as u64
}
