#[cfg(target_arch = "bpf")]
#[inline]
pub(crate) fn widen_mul_u64(a: u64, b: u64) -> (u64, u64) {
    let a_lo = a & 0xFFFF_FFFF;
    let a_hi = a >> 32;
    let b_lo = b & 0xFFFF_FFFF;
    let b_hi = b >> 32;

    let t0 = a_lo * b_lo;
    let lo0 = t0 & 0xFFFF_FFFF;
    let carry = t0 >> 32;

    let t1 = a_hi * b_lo + carry;
    let mid0 = t1 & 0xFFFF_FFFF;
    let carry1 = t1 >> 32;

    let t2 = a_lo * b_hi + mid0;
    let lo1 = t2 & 0xFFFF_FFFF;
    let carry2 = t2 >> 32;

    let hi = a_hi * b_hi + carry1 + carry2;
    let lo = lo0 | (lo1 << 32);
    (lo, hi)
}

#[cfg(target_arch = "bpf")]
#[inline]
pub(crate) fn normalize_f64(significand: u64) -> (i32, u64) {
    let implicit_bit: u64 = 1u64 << 52;
    let shift = significand
        .leading_zeros()
        .wrapping_sub(implicit_bit.leading_zeros());
    (1i32.wrapping_sub(shift as i32), significand << shift)
}
