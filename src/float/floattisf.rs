use super::fromi128::{abs128, u128_f32_bits};

/// i128 to f32, round to nearest, ties to even. The `i128` comes in `r1`
/// (low half) and `r2` (high half); the result is zero-extended. The sign is
/// ORed into the bits of the magnitude's conversion.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floattisf(i: i128) -> u64 {
    let hi = (i >> 64) as u64;
    let (lo, h) = abs128(i as u64, hi);
    (u128_f32_bits(lo, h) | (hi >> 63) << 31) as u32 as u64
}
