#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixdfdi(f: f64) -> i64 {
    let fbits = f.to_bits();
    // `|f|`'s bits, shifted left by one (the sign shifted out).
    let a2 = fbits << 1;

    if a2 < 0x3FF0_0000_0000_0000 << 1 {
        // `|f| < 1`
        0
    } else if a2 < 1086u64 << 53 {
        // `1 <= |f| < 2^63`: the significand, implicit bit on bit 63, shifted
        // right by `1086 - E <= 63` (the biased exponent `E` is at least 1023).
        let m = (1u64 << 63) | (a2 << 10);
        let s = 1086u32.wrapping_sub((a2 >> 53) as u32);
        let r = unsafe { m.unchecked_shr(s) };
        // Negate for a negative input: `sign` is all ones or zero.
        let sign = ((fbits as i64) >> 63) as u64;
        ((r ^ sign).wrapping_sub(sign)) as i64
    } else if a2 <= 0x7FF0_0000_0000_0000 << 1 {
        // `2^63 <= |f| <= ∞`: `i64::MAX`, or `i64::MIN` for a negative input.
        i64::MAX.wrapping_add((fbits >> 63) as i64)
    } else {
        // NaN
        0
    }
}
