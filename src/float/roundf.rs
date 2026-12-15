/// `roundf(x)`: f32 round to nearest, ties away from zero.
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
/// For `1 ≤ |x| < 2^23` half a unit, `2^(j+32)`, is added before the
/// clearing (a carry into the exponent is the right result). `0.5 ≤ |x| < 1`
/// (`j = 23`) gives `±1` and `|x| < 0.5` gives `±0`, with the sign of `x`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn roundf(x: f32) -> u64 {
    let k = (x.to_bits() as u64) << 32;
    let j = 149u64.wrapping_sub((k >> 55) & 0xff);
    let r = if j <= 22 {
        let mask = unsafe { (u64::MAX << 33).unchecked_shl(j as u32) };
        let half = unsafe { (1u64 << 32).unchecked_shl(j as u32) };
        k.wrapping_add(half) & mask
    } else if (j as i64) < 0 {
        k
    } else {
        let s = k & (1 << 63);
        if j == 23 {
            s | 0x3F80_0000 << 32
        } else {
            s
        }
    };
    r >> 32
}
