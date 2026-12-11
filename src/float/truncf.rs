/// `truncf(x)`: f32 round toward zero.
///
/// The f32 is the low half of the argument register (the high half is
/// ignored), and the result comes back zero-extended. The body works on
/// `k = bits << 32`, the f32 on top of a `u64` (the shift drops the high
/// half), and every path ends in one `r >> 32`, which zero-extends: a path
/// returning `x` itself would let LLVM return the argument register as it is,
/// high half included, and an `f32` constant would be a sign-extended `mov`.
/// With `E` the biased exponent and `j = 149 - E` (wrapping), `j ≤ 22` is the
/// range `1 ≤ |x| < 2^23`, whose `j + 1` fraction bits below the units bit
/// sit at bits `32 ..= j + 32` of `k` (the mask `-2 << 32 << j` clears them).
/// `|x| ≥ 2^23`, `±∞` and NaN (`j` wrapped below 0; a NaN comes back bit for
/// bit, not quieted) are returned unchanged.
/// `|x| < 1` gives `±0` with the sign of `x`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn truncf(x: f32) -> u64 {
    let k = (x.to_bits() as u64) << 32;
    let j = 149u64.wrapping_sub((k >> 55) & 0xff);
    let r = if j <= 22 {
        k & unsafe { (u64::MAX << 33).unchecked_shl(j as u32) }
    } else if (j as i64) < 0 {
        k
    } else {
        k & (1 << 63)
    };
    r >> 32
}
