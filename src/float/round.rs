/// `round(x)`: round to nearest, ties away from zero.
///
/// With `E` the biased exponent and `j = 1074 - E` (wrapping), `j ≤ 51` is
/// the range `1 ≤ |x| < 2^52`: half a unit, `2^j`, is added to the bit
/// pattern (a carry into the exponent is the right result), then the `j + 1`
/// fraction bits below the units bit are cleared (the mask `-2 << j`).
/// Otherwise `|x| ≥ 2^52`, `±∞` and NaN (`j` wrapped below 0; a NaN comes
/// back bit for bit, not quieted) are returned unchanged, `0.5 ≤ |x| < 1`
/// (`j = 52`) gives `±1` and `|x| < 0.5` gives `±0`, with the sign of `x`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn round(x: f64) -> f64 {
    let b = x.to_bits();
    let j = 1074u64.wrapping_sub((b >> 52) & 0x7ff);
    if j <= 51 {
        let mask = unsafe { (u64::MAX << 1).unchecked_shl(j as u32) };
        let half = unsafe { 1u64.unchecked_shl(j as u32) };
        return f64::from_bits(b.wrapping_add(half) & mask);
    }
    if (j as i64) < 0 {
        return x;
    }
    let s = b & (1 << 63);
    f64::from_bits(if j == 52 {
        s | 0x3FF0_0000_0000_0000
    } else {
        s
    })
}
