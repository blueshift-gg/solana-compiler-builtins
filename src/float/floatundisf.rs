use super::f32conv::u64_bits;

/// u64 to f32, round to nearest, ties to even. The result is zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatundisf(i: u64) -> u64 {
    u64_bits(i, 0) as u32 as u64
}
