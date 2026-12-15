use super::f32conv::u64_bits;
use core::hint::cold_path;

/// i64 to f32, round to nearest, ties to even. The result is zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatdisf(i: i64) -> u64 {
    if i >= 0 {
        // Not cold: the hint puts this side out of line, so that the test is
        // one `if r1 s> -1` (see `u64_bits`).
        cold_path();
        return u64_bits(i as u64, 0) as u32 as u64;
    }
    // `|i|`, at most `2^63`, and the sign bit.
    u64_bits(i.wrapping_neg() as u64, 1 << 31) as u32 as u64
}
