use super::udivmod128::udivmod128;

#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn __udivti3(n: u128, d: u128) -> u128 {
    udivmod128(n, d).0
}
