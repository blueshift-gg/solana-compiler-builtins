use super::divdf3::__divdf3;
use super::muldf3::__muldf3;

/// `a` raised to the integer power `b` (`f64::powi`, LLVM's `llvm.powi.f64.i32`).
///
/// `powi` is not an IEEE operation: its result is that of an algorithm, here
/// compiler-rt's and upstream `compiler_builtins`' square-and-multiply over the
/// bits of `|b|`, every product and the final reciprocal rounded once
/// (`__muldf3`, `__divdf3`):
///
/// ```text
/// r = 1; loop { if |b| odd: r = r * a; |b| >>= 1; if |b| == 0: break; a = a * a }
/// result = if b < 0 { 1 / r } else { r }
/// ```
///
/// The same products in the same order, except the first `1 * a`, which is
/// `a` for every non-NaN `a` (and a NaN for a NaN): the trailing zero bits of
/// `|b|` only square `a`, and the lowest set bit sets `r = a` ([`pow`]).
/// The sign of `b` picks one of two copies of the loop, so that nothing but
/// `a`, `r`, `|b|` and the mask `m` lives across the calls (in the callee-saved
/// registers).
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __powidf2(a: f64, b: i32) -> f64 {
    let n = b.unsigned_abs() as u64;
    if b < 0 {
        __divdf3(1.0, pow(a, n))
    } else {
        pow(a, n)
    }
}

/// `a^n` by square and multiply, `1` for `n = 0`.
///
/// `m` walks up the bits of `n` (`n` itself is never shifted, so that one
/// register holds it across the calls, and the power `a` stays in the return
/// register between the calls). After the trailing zero bits (each a squaring
/// of `a`) and the lowest set bit (`r = a`), every further round squares `a`
/// and multiplies `r` by it where the bit is set; the round of the top bit
/// returns `r`, or `a` when `n` is a power of two.
#[inline(always)]
fn pow(a: f64, n: u64) -> f64 {
    if n == 0 {
        return 1.0;
    }
    let mut a = a;
    // `m`: the bit of `n` the round takes.
    let mut m = 1u64;
    while n & m == 0 {
        m <<= 1;
        a = __muldf3(a, a);
    }
    m <<= 1;
    if m > n {
        return a;
    }
    let mut r = a;
    loop {
        a = __muldf3(a, a);
        if n & m != 0 {
            r = __muldf3(r, a);
            m <<= 1;
            if m > n {
                return r;
            }
        } else {
            m <<= 1;
        }
    }
}
