//! The IEEE 754-2019 minimum and maximum operations (`fminimum_num`,
//! `fmaximum_num`, `fminimum`, `fmaximum`) and `fdim`, on the bit patterns.
//!
//! Every non-NaN pair is ordered with `-0 < +0` (the strongest reading of
//! LLVM's `llvm.minimumnum`/`llvm.minimum` and of C23's `fminimum_num`/
//! `fminimum`): a call that carries `nsz` may take either zero, and this
//! always gives the IEEE one. A NaN result is the quiet NaN `f64::NAN`
//! (IEEE 754-2019 §6.2: a signaling NaN operand gives a quiet NaN; LLVM's
//! `llvm.minimumnum` returns a quiet NaN), whatever the operands' payloads.

/// Whether `x` is a NaN: the bits below the sign exceed the infinity's
/// (shifted out of the sign, so one constant serves both operands).
#[inline(always)]
pub(crate) fn is_nan(x: u64) -> bool {
    x << 1 > 0xFFE0_0000_0000_0000
}

/// `a` if `x < y`, else `b`, for the non-NaN patterns `x`, `y` (`-0 < +0`).
/// As signed integers, sign and magnitude order the nonnegative patterns
/// and put every negative one below them, but reverse the negative ones
/// among themselves: so `x < y` when `x <s y` and `y` is nonnegative, or when
/// `y <s x` and `x` is negative. Equal patterns may give either (they are
/// the same value).
#[inline(always)]
pub(crate) fn pick_lt(x: u64, y: u64, a: f64, b: f64) -> f64 {
    let (x, y) = (x as i64, y as i64);
    if x < y {
        if y > -1 {
            a
        } else {
            b
        }
    } else if x > -1 {
        b
    } else {
        a
    }
}
