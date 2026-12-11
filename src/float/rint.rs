/// `rint(x)` (Rust's `round_ties_even`): round to nearest, ties to even.
///
/// With `E` the biased exponent and `j = 1074 - E` (wrapping), `j ≤ 51` is
/// the range `1 ≤ |x| < 2^52`: `2^j - 1` (just under half a unit) plus the
/// units bit (bit `j + 1` of the pattern; for `j = 51` the low exponent bit,
/// which is 1 for `E = 1023` as the units digit is) is added to the bit
/// pattern, so a tie carries only from an odd units digit (a carry into the
/// exponent is the right result), then the `j + 1` fraction bits below the
/// units bit are cleared (the mask `-2 << j`). Otherwise `|x| ≥ 2^52`, `±∞`
/// and NaN (`j` wrapped below 0; a NaN comes back bit for bit, not quieted)
/// are returned unchanged, `0.5 < |x| < 1` (`j = 52`, a nonzero fraction)
/// gives `±1` and `|x| ≤ 0.5` gives `±0`, with the sign of `x`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn rint(x: f64) -> f64 {
    let b = x.to_bits();
    let j = 1074u64.wrapping_sub((b >> 52) & 0x7ff);
    if j <= 51 {
        let mask = unsafe { (u64::MAX << 1).unchecked_shl(j as u32) };
        let half = unsafe { 1u64.unchecked_shl(j as u32) };
        let odd = (unsafe { b.unchecked_shr(j as u32) } >> 1) & 1;
        return f64::from_bits(b.wrapping_add(half.wrapping_sub(1)).wrapping_add(odd) & mask);
    }
    if (j as i64) < 0 {
        return x;
    }
    // `|x| < 1` here: `±1` exactly when `|x| > 0.5` (the bits without the sign).
    let s = b & (1 << 63);
    f64::from_bits(if b << 1 > 0x7FC0_0000_0000_0000 {
        s | 0x3FF0_0000_0000_0000
    } else {
        s
    })
}
