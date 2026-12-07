use super::udivmod128::udivmod128;

#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[unsafe(no_mangle)]
pub unsafe fn __modti3(n: i128, d: i128) -> i128 {
    let r = udivmod128(n.unsigned_abs(), d.unsigned_abs()).1 as i128;
    if n < 0 {
        r.wrapping_neg()
    } else {
        r
    }
}
