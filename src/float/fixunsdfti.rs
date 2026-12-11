/// f64 to u128, truncating toward zero, saturating as Rust's `as u128`: NaN and
/// every negative input (`-0.5`, `-∞`) give 0, values from `2^128` and `+∞`
/// give `u128::MAX`. The result is returned as two 64-bit halves, the low one
/// in `r0` and the high one in `r2`, as `__udivti3` returns its quotient.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixunsdfti(f: f64) -> u128 {
    let fbits = f.to_bits();
    // The significand with the implicit bit on bit 63.
    let m = (1u64 << 63) | (fbits << 11);
    if fbits < 1087u64 << 52 {
        if fbits < 0x3FF0_0000_0000_0000 {
            // `+0`, and positive below 1.0
            0
        } else {
            // `1 <= f < 2^64`: as `__fixunsdfdi`, `m` shifted right by
            // `1086 - E <= 63`.
            let s = 1086u32.wrapping_sub((fbits >> 52) as u32);
            unsafe { m.unchecked_shr(s) as u128 }
        }
    } else if fbits < 1151u64 << 52 {
        // `2^64 <= f < 2^128`: `m` times `2^u`, `u = E - 1086` in `1..=64`;
        // `k = u - 1 = E - 1087` in `0..=63`. The high half is
        // `m >> (64 - u) = m >> (63 - k)`, the low half `m << u`, that is
        // `(m << 1) << k`, and `m << 1` drops the implicit bit: `fbits << 12`.
        let k = (fbits >> 52).wrapping_sub(1087);
        let hi = unsafe { m.unchecked_shr((k ^ 63) as u32) };
        let lo = unsafe { (fbits << 12).unchecked_shl(k as u32) };
        ((hi as u128) << 64) | lo as u128
    } else if fbits <= 0x7FF0_0000_0000_0000 {
        // `2^128 <= f <= +∞`
        u128::MAX
    } else {
        // NaN, and every negative input
        0
    }
}
