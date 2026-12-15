use super::adddf3::__adddf3;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __subdf3(a: f64, b: f64) -> f64 {
    // IEEE-754 subtraction is addition with the sign of the second operand flipped.
    __adddf3(a, f64::from_bits(b.to_bits() ^ (1u64 << 63)))
}
