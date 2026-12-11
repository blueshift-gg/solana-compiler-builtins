/// f64 to i128, truncating toward zero, saturating as Rust's `as i128`: NaN
/// gives 0, magnitudes from `2^127` (and `±∞`) give `i128::MAX` or `i128::MIN`
/// by the sign. The result is returned as two 64-bit halves, the low one in
/// `r0` and the high one in `r2`, as `__divti3` returns its quotient.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixdfti(f: f64) -> i128 {
    let fbits = f.to_bits();
    // `|f|`'s bits, shifted left by one (the sign shifted out).
    let a2 = fbits << 1;
    // All ones for a negative input, else 0.
    let neg = ((fbits as i64) >> 63) as u64;

    if a2 < 1087u64 << 53 {
        if a2 < 0x3FF0_0000_0000_0000 << 1 {
            // `|f| < 1`
            0
        } else {
            // `1 <= |f| < 2^64`: as `__fixdfdi`, the magnitude `r` is the
            // significand, implicit bit on bit 63, shifted right by `1086 - E`.
            // `r >= 1`, so `-r` is `-r mod 2^64` with the high half all ones.
            let m = (1u64 << 63) | (a2 << 10);
            let s = 1086u32.wrapping_sub((a2 >> 53) as u32);
            let r = unsafe { m.unchecked_shr(s) };
            let lo = (r ^ neg).wrapping_sub(neg);
            (((neg as u128) << 64) | lo as u128) as i128
        }
    } else if a2 < 1150u64 << 53 {
        // `2^64 <= |f| < 2^127`: the significand with the implicit bit on
        // bit 62, `m`, times `2^(E - 1085)`, `E - 1085` in `2..=64`; `m` has
        // ten trailing zeros, so negating `m` negates the product. With `sm`
        // the signed `m`, the high half is `sm >> (1149 - E)` (arithmetic,
        // `1149 - E` in `0..=62`) and the low half `sm << (E - 1085)`, that is
        // `(sm << 1) << k`, `k = E - 1086` in `1..=63`, `1149 - E = 63 - k`.
        let m = ((1u64 << 63) | (a2 << 10)) >> 1;
        let sm = (m ^ neg).wrapping_sub(neg);
        let k = (a2 >> 53).wrapping_sub(1086);
        let hi = unsafe { (sm as i64).unchecked_shr((k ^ 63) as u32) } as u64;
        let lo = unsafe { (sm << 1).unchecked_shl(k as u32) };
        (((hi as u128) << 64) | lo as u128) as i128
    } else if a2 <= 0x7FF0_0000_0000_0000 << 1 {
        // `2^127 <= |f| <= ∞`: `i128::MAX`, or `i128::MIN` for a negative input.
        (((i64::MAX as u64 ^ neg) as u128) << 64 | !neg as u128) as i128
    } else {
        // NaN
        0
    }
}
