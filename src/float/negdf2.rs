#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __negdf2(a: f64) -> f64 {
    f64::from_bits(a.to_bits() ^ (1u64 << 63))
}
