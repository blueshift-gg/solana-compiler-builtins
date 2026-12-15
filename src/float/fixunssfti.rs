/// f32 to u128, truncating toward zero, saturating as Rust's `as u128`: NaN and
/// every negative input (`-0.5`, `-∞`) give 0, `+∞` gives `u128::MAX` (every
/// finite f32 is below `2^128`). Only the low 32 bits of the argument register
/// are read. The result is returned as two 64-bit halves, the low one in `r0`
/// and the high one in `r2`, as `__udivti3` returns its quotient.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixunssfti(f: f32) -> u128 {
    // The bits in the high half (the shift drops the register's high half).
    let h = (f.to_bits() as u64) << 32;
    // As in `__fixunssfdi`: offset by `1.0`, so `d >> 55 = E - 127` for
    // `f >= 1`.
    let d = h.wrapping_sub(0x3F80_0000 << 32);
    // The significand with the implicit bit on bit 63.
    let m = (h << 8) | 1 << 63;
    if d < (0x5F80_0000 - 0x3F80_0000) << 32 {
        // `1 <= f < 2^64`: as `__fixunssfdi`, `m` shifted right by
        // `190 - E = 63 - (E - 127)`.
        let s = ((d >> 55) ^ 63) as u32;
        unsafe { m.unchecked_shr(s) as u128 }
    } else if d < (0x7F80_0000 - 0x3F80_0000) << 32 {
        // `2^64 <= f < ∞`: `m` times `2^u`, `u = E - 190` in `1..=64`, with
        // `e = d >> 55 = E - 127` in `64..=127`. The high half is
        // `m >> (64 - u) = m >> (127 - e)`, the low half `m << u`, that is
        // `(m << 1) << (e - 64)`, and `m << 1` drops the implicit bit: `h << 9`.
        let e = d >> 55;
        let hi = unsafe { m.unchecked_shr((e ^ 127) as u32) };
        let lo = unsafe { (h << 9).unchecked_shl((e ^ 64) as u32) };
        ((hi as u128) << 64) | lo as u128
    } else if d == (0x7F80_0000 - 0x3F80_0000) << 32 {
        // `+∞`
        u128::MAX
    } else {
        // `f < 1` (wrapped below `1.0`), NaN, and every negative input.
        0
    }
}
