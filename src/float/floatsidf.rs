use super::floatunsidf::u32_bits;
use core::hint::cold_path;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatsidf(i: i32) -> f64 {
    let mut x = i as i64 as u64;
    // `|i|` (at most 2^31) and the exponent base, with the sign bit folded
    // in: `1053 + 2048` puts bit 11 of `e` on the sign bit of `e << 52`.
    let mut e = 1053;
    if (x as i64) < 0 {
        cold_path();
        x = x.wrapping_neg();
        e = 1053 + 2048;
    }
    f64::from_bits(u32_bits(x, e))
}
