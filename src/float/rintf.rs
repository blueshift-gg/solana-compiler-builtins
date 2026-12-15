/// `rintf(x)` (Rust's `f32::round_ties_even`): round to nearest, ties to even.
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
/// For `1 ≤ |x| < 2^23`, `u = k >> j` puts the units bit at bit 33 and the
/// half at bit 32 (bits `0 ..= 31` are zero); adding `2^32 - 1` plus the units
/// bit carries into bit 33 exactly above a half, or at a half from an odd
/// units digit (a carry into the exponent is the right result), and the bits
/// below 33 are dropped (`>> 33`, then `<< (j + 33)` back). `0.5 < |x| < 1`
/// gives `±1` and `|x| ≤ 0.5` gives `±0`, with the sign of `x`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn rintf(x: f32) -> u64 {
    let k = (x.to_bits() as u64) << 32;
    let j = 149u64.wrapping_sub((k >> 55) & 0xff);
    let r = if j <= 22 {
        let u = unsafe { k.unchecked_shr(j as u32) };
        let v = u.wrapping_add((1 << 32) - 1).wrapping_add((u >> 33) & 1);
        unsafe { (v >> 33).unchecked_shl((j as u32).wrapping_add(33)) }
    } else if (j as i64) < 0 {
        k
    } else {
        let s = k & (1 << 63);
        if k << 1 > 0x3F00_0000 << 33 {
            s | 0x3F80_0000 << 32
        } else {
            s
        }
    };
    r >> 32
}
