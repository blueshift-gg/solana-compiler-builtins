use super::fromi128::u128_f64_bits;

/// u128 to f64, round to nearest, ties to even. The `u128` comes in `r1`
/// (low half) and `r2` (high half).
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatuntidf(i: u128) -> f64 {
    f64::from_bits(u128_f64_bits(i as u64, (i >> 64) as u64))
}
