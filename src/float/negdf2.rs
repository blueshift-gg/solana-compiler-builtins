#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[unsafe(no_mangle)]
pub extern "C" fn __negdf2(a: f64) -> f64 {
    f64::from_bits(a.to_bits() ^ (1u64 << 63))
}
