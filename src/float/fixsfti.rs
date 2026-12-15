/// f32 to i128, truncating toward zero, saturating as Rust's `as i128`: NaN
/// gives 0, magnitudes from `2^127` (and `±∞`) give `i128::MAX` or `i128::MIN`
/// by the sign. Only the low 32 bits of the argument register are read. The
/// result is returned as two 64-bit halves, the low one in `r0` and the high
/// one in `r2`, as `__divti3` returns its quotient.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixsfti(f: f32) -> i128 {
    // The bits in the high half (the shift drops the register's high half):
    // the sign is the register's.
    let h = (f.to_bits() as u64) << 32;
    // As in `__fixsfdi`: `|f|`'s bits on top, offset by `1.0`, so
    // `d >> 56 = E - 127` for `|f| >= 1`.
    let d = (h << 1).wrapping_sub(0x3F80_0000 << 33);
    // All ones for a negative input, else 0.
    let neg = ((h as i64) >> 63) as u64;
    if d < (0x5F80_0000 - 0x3F80_0000) << 33 {
        // `1 <= |f| < 2^64`: the magnitude `r` as in `__fixunssfdi`; `r >= 1`,
        // so `-r` is `(-r mod 2^64)` with the high half all ones.
        let m = (h << 8) | 1 << 63;
        let s = ((d >> 56) ^ 63) as u32;
        let r = unsafe { m.unchecked_shr(s) };
        let lo = (r ^ neg).wrapping_sub(neg);
        (((neg as u128) << 64) | lo as u128) as i128
    } else if d < (0x7F00_0000 - 0x3F80_0000) << 33 {
        // `2^64 <= |f| < 2^127`: the significand with the implicit bit on
        // bit 62, `m`, times `2^(E - 189)`, `E - 189` in `2..=64`; `m` has 39
        // trailing zeros, so negating `m` negates the product. With `sm` the
        // signed `m`, the high half is `sm >> (253 - E)` (arithmetic, `253 - E`
        // in `0..=62`) and the low half `sm << (E - 189)`, that is
        // `(sm << 1) << j`, `j = E - 190 = (d >> 56) - 63` in `1..=63`,
        // `253 - E = 63 - j`.
        let m = ((h << 8) | 1 << 63) >> 1;
        let sm = (m ^ neg).wrapping_sub(neg);
        let j = (d >> 56).wrapping_sub(63);
        let hi = unsafe { (sm as i64).unchecked_shr((j ^ 63) as u32) } as u64;
        let lo = unsafe { (sm << 1).unchecked_shl(j as u32) };
        (((hi as u128) << 64) | lo as u128) as i128
    } else if d <= (0x7F80_0000 - 0x3F80_0000) << 33 {
        // `2^127 <= |f| <= ∞`: `i128::MAX`, or `i128::MIN` for a negative input.
        (((i64::MAX as u64 ^ neg) as u128) << 64 | !neg as u128) as i128
    } else {
        // `|f| < 1` (wrapped below `1.0`), and NaN.
        0
    }
}
