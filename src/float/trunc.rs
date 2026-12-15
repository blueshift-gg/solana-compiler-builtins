/// `trunc(x)`: round toward zero.
///
/// With `E` the biased exponent and `j = 1074 - E` (wrapping), `j ≤ 51` is
/// the range `1 ≤ |x| < 2^52`, where the `j + 1` fraction bits below the units
/// bit are cleared (the mask `-2 << j`). Otherwise `|x| ≥ 2^52`, `±∞` and NaN
/// (`j` wrapped below 0; a NaN comes back bit for bit, not quieted) are
/// returned unchanged, and `|x| < 1` gives `±0` with the sign of `x`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn trunc(x: f64) -> f64 {
    let b = x.to_bits();
    let j = 1074u64.wrapping_sub((b >> 52) & 0x7ff);
    if j <= 51 {
        return f64::from_bits(b & unsafe { (u64::MAX << 1).unchecked_shl(j as u32) });
    }
    if (j as i64) < 0 {
        return x;
    }
    f64::from_bits(b & (1 << 63))
}
