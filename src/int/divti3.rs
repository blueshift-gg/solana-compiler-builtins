use super::udivti3::__udivti3;

/// Two's complement negation on the 64-bit halves: `!hi + 1` only when `lo` is 0 (no borrow),
/// which is cheaper on the VM than `u128::wrapping_neg`'s carry select
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) fn neg(v: u128) -> u128 {
    let (lo, hi) = (v as u64, (v >> 64) as u64);
    let hi = if lo == 0 { (!hi).wrapping_add(1) } else { !hi };
    ((hi as u128) << 64) | lo.wrapping_neg() as u128
}

/**
 * i128 division truncating toward zero: the proved `__udivti3` on the magnitudes, then the
 * quotient negated when the signs differ. Calling it costs a `call` and an `exit`, but inlining
 * `udivmod128` here costs more (register pressure: up to 7 CU on the wide paths) and would need
 * its own proof of the division loop
 *
 * `b == 0` gives 0 and `i128::MIN / -1` gives `i128::MIN` (the magnitude `2^127` read back as
 * `i128`), safe Rust never gets here with either because `/` checks both first
 **/
#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn __divti3(a: i128, b: i128) -> i128 {
    let n = if a < 0 { neg(a as u128) } else { a as u128 };
    let d = if b < 0 { neg(b as u128) } else { b as u128 };
    let q = unsafe { __udivti3(n, d) };
    if ((a ^ b) >> 64) as i64 >= 0 {
        q as i128
    } else {
        neg(q) as i128
    }
}
