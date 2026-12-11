/// f64 to f32, round to nearest, ties to even: overflow to infinity, gradual
/// underflow, a NaN to the quiet NaN of the same sign.
///
/// The result is returned zero-extended: LLVM's callers take the `f32` in `r0`
/// as zero-extended (they pass it on as an argument, or as `to_bits() as u64`,
/// unmasked), so every value computed here stays below `2^32`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __truncdfsf2(a: f64) -> u64 {
    let rep = a.to_bits();
    let abs = (rep << 1) >> 1;
    let res = if abs < 0x3810_0000_0000_0000 {
        // Below `2^-126`, the smallest normal f32.
        if abs < 0x3690_0000_0000_0000 {
            // Below `2^-150`: rounds to zero.
            0
        } else {
            // A subnormal f32 (or a carry to the smallest normal): the
            // significand `sig = 2^52 + f` times `2^(e - 1075)` is `sig / 2^s`
            // units of `2^-149`, `s = 926 - e` in `30..=53`. Round to nearest
            // even: add `2^(s-1) - 1` and the kept lsb, then truncate.
            let e = abs >> 52;
            let sig = abs.wrapping_sub(e.wrapping_sub(1) << 52);
            let s = 926u64.wrapping_sub(e) as u32;
            // `s` is in `30..=53` here.
            let lsb = unsafe { sig.unchecked_shr(s) } & 1;
            let half = unsafe { 1u64.unchecked_shl(s.wrapping_sub(1)) }.wrapping_sub(1);
            unsafe { sig.wrapping_add(half).wrapping_add(lsb).unchecked_shr(s) }
        }
    } else if abs < 0x47F0_0000_0000_0000 {
        // A normal f32, or a carry to infinity: drop 29 bits, rounding to
        // nearest even as above, and rebias the exponent by `1023 - 127`.
        let lsb = (rep >> 29) & 1;
        abs.wrapping_add(lsb)
            .wrapping_add(((1u64 << 28) - 1).wrapping_sub(896 << 52))
            >> 29
    } else if abs > 0x7FF0_0000_0000_0000 {
        0x7FC0_0000
    } else {
        0x7F80_0000
    };
    let sign = (rep >> 63) << 31;
    res | sign
}
