/// `ceil(x)`: round toward `+∞`.
///
/// With `E` the biased exponent and `j = 1074 - E` (wrapping), `j ≤ 51` is
/// the range `1 ≤ |x| < 2^52`: the `j + 1` fraction bits below the units bit
/// are cleared (the mask `-2 << j`), and a positive `x` with a nonzero
/// fraction then adds one unit, `2^(j+1)` (`- mask`), to the bit pattern (a
/// carry into the exponent is the right result). Otherwise `|x| ≥ 2^52`,
/// `±∞` and NaN (`j` wrapped below 0; a NaN comes back bit for bit, not
/// quieted) are returned unchanged, and `|x| < 1` gives `1` for `x > 0`,
/// `+0` for `+0` and `-0` for `x ≤ -0`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn ceil(x: f64) -> f64 {
    let b = x.to_bits();
    let j = 1074u64.wrapping_sub((b >> 52) & 0x7ff);
    if j <= 51 {
        let mask = unsafe { (u64::MAX << 1).unchecked_shl(j as u32) };
        let t = b & mask;
        if t != b && (b as i64) >= 0 {
            return f64::from_bits(t.wrapping_sub(mask));
        }
        return f64::from_bits(t);
    }
    if (j as i64) < 0 {
        return x;
    }
    f64::from_bits(if (b as i64) > 0 {
        0x3FF0_0000_0000_0000
    } else {
        b & (1 << 63)
    })
}
