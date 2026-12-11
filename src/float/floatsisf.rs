use super::f32conv::u32_bits;
use core::hint::cold_path;

/// i32 to f32, round to nearest, ties to even. Only the low 32 bits of the
/// argument register are read; the result is zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatsisf(i: i32) -> u64 {
    // The i32 in the high half: its sign is the register's, and negating the
    // register negates it.
    let k = (i as u32 as u64) << 32;
    if (k as i64) >= 0 {
        // Not cold: the hint puts this side out of line, so that the test is
        // one `if r s> -1` (see `u64_bits`).
        cold_path();
        return u32_bits(k >> 32, 0) as u32 as u64;
    }
    // `|i|`, at most `2^31`, and the sign bit.
    u32_bits(k.wrapping_neg() >> 32, 1 << 31) as u32 as u64
}
