use super::fromi128::u128_f32_bits;

/// u128 to f32, round to nearest, ties to even. The `u128` comes in `r1`
/// (low half) and `r2` (high half); the result is zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatuntisf(i: u128) -> u64 {
    u128_f32_bits(i as u64, (i >> 64) as u64) as u32 as u64
}
