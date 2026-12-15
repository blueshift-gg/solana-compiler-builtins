use core::hint::cold_path;

/// The bits of the f64 `x` for `x < 2^32` (`0` for `0`), with the biased
/// exponent field offset by `e - 1053`: normalizes `x` to bit 31 by a binary
/// search, each step shifting `x` and lowering `e`, then returns
/// `(e << 52) + (x << 21)` (bit 31 of `x` lands on bit 52 and adds one to the
/// exponent field). Exact: a 32-bit integer has at most 32 significant bits.
/// `e = 1053` gives the positive result and `e = 1053 + 2048` the negative
/// one (the 2048 lands on the sign bit). Shared with `__floatsidf`.
///
/// The `cold_path` hints keep each step a branch over its shift (3
/// instructions): without them LLVM turns the two updates into two selects,
/// which sBPF lowers to a branch and a move each, plus the speculated shift.
#[inline(always)]
pub(crate) fn u32_bits(mut x: u64, mut e: u64) -> u64 {
    if x < 1 << 16 {
        cold_path();
        x <<= 16;
        e = e.wrapping_sub(16);
    }
    if x < 1 << 24 {
        cold_path();
        x <<= 8;
        e = e.wrapping_sub(8);
    }
    if x < 1 << 28 {
        cold_path();
        x <<= 4;
        e = e.wrapping_sub(4);
    }
    if x < 1 << 30 {
        cold_path();
        x <<= 2;
        e = e.wrapping_sub(2);
    }
    if x < 1 << 31 {
        cold_path();
        // Only here can `x` be 0 (it is below every threshold).
        if x == 0 {
            return 0;
        }
        x <<= 1;
        e = e.wrapping_sub(1);
    }
    (e << 52).wrapping_add(x << 21)
}

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatunsidf(i: u32) -> f64 {
    f64::from_bits(u32_bits(i as u64, 1053))
}
