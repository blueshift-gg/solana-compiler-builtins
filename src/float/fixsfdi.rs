/// f32 to i64, truncating toward zero, saturating as Rust's `as i64`: NaN
/// gives 0, magnitudes from `2^63` (and `±∞`) give `i64::MAX` or `i64::MIN`
/// by the sign. Only the low 32 bits of the argument register are read.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixsfdi(f: f32) -> i64 {
    let x = f.to_bits() as u64;
    // The bits in the high half: the sign is the register's.
    let k = x << 32;
    // `|f|`'s bits on top, offset by `1.0`: `d < (2^63 - 1.0)` (as bit
    // patterns) is `1 ≤ |f| < 2^63`.
    let d = (k << 1).wrapping_sub(0x3F80_0000 << 33);
    if d < (0x5F00_0000 - 0x3F80_0000) << 33 {
        // The significand, implicit bit on bit 63 (as in `__fixunssfdi`), shifted right by
        // `190 - E = 63 - (E - 127)`, `E - 127 = d >> 56` in `0..=62`, then
        // negated for a negative input.
        let m = (x | 0x80_0000) << 40;
        let s = ((d >> 56) ^ 63) as u32;
        let r = unsafe { m.unchecked_shr(s) };
        // All ones for a negative input, else 0.
        let neg = ((k as i64) >> 63) as u64;
        ((r ^ neg).wrapping_sub(neg)) as i64
    } else if d <= (0x7F80_0000 - 0x3F80_0000) << 33 {
        // `2^63 ≤ |f| ≤ ∞`: `i64::MAX`, or `i64::MIN` for a negative input.
        i64::MAX ^ ((k as i64) >> 63)
    } else {
        // `|f| < 1` (wrapped below `1.0`), and NaN.
        0
    }
}
