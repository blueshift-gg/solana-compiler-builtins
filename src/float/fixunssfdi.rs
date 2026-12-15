/// f32 to u64, truncating toward zero, saturating as Rust's `as u64`: NaN and
/// every negative input (`-0.5`, `-∞`) give 0, values from `2^64` and `+∞`
/// give `u64::MAX`. Only the low 32 bits of the argument register are read.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixunssfdi(f: f32) -> u64 {
    let x = f.to_bits() as u64;
    // The bits in the high half (the shift drops the register's high half),
    // offset by `1.0`: `d < (2^64 - 1.0)` (as bit patterns) is `1 ≤ f < 2^64`.
    let d = (x << 32).wrapping_sub(0x3F80_0000 << 32);
    if d < (0x5F80_0000 - 0x3F80_0000) << 32 {
        // The significand, implicit bit on bit 63 (setting the exponent's
        // lowest bit sets it; the shift drops the rest of the exponent and the
        // high half), shifted right by `190 - E = 63 - (E - 127)`,
        // `E - 127 = d >> 55` in `0..=63`.
        let m = (x | 0x80_0000) << 40;
        let s = ((d >> 55) ^ 63) as u32;
        unsafe { m.unchecked_shr(s) }
    } else if d <= (0x7F80_0000 - 0x3F80_0000) << 32 {
        // `2^64 ≤ f ≤ +∞`
        u64::MAX
    } else {
        // `f < 1` (wrapped below `1.0`), NaN, and every negative input.
        0
    }
}
