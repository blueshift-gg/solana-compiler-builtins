use super::divsf3::__divsf3;
use super::mulsf3::__mulsf3;

/// `a` raised to the integer power `b` (`f32::powi`, LLVM's `llvm.powi.f32.i32`).
///
/// `powi` is not an IEEE operation: its result is that of an algorithm, here
/// compiler-rt's and upstream `compiler_builtins`' square-and-multiply over the
/// bits of `|b|`, every product and the final reciprocal rounded once
/// (`__mulsf3`, `__divsf3`):
///
/// ```text
/// r = 1; loop { if |b| odd: r = r * a; |b| >>= 1; if |b| == 0: break; a = a * a }
/// result = if b < 0 { 1 / r } else { r }
/// ```
///
/// The same products in the same order, except the first `1 * a`, which is
/// `a` for every non-NaN `a` (and a NaN for a NaN): the trailing zero bits of
/// `|b|` only square `a`, and the lowest set bit sets `r = a` ([`pow`]).
/// Only the low halves of the argument registers are read; the result is the
/// `f32`'s bits, zero-extended (`-> u64`, as for the other f32 libcalls).
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __powisf2(a: f32, b: i32) -> u64 {
    let n = b.unsigned_abs() as u64;
    if b < 0 {
        __divsf3(1.0, f32::from_bits(pow(a, n, false) as u32))
    } else {
        pow(a, n, true)
    }
}

/// `a^n` by square and multiply as zero-extended bits, `1` for `n = 0`.
///
/// `m` walks up the bits of `n` (`n` itself is never shifted, so that one
/// register holds it across the calls). After the trailing zero bits (each a
/// squaring of `a`) and the lowest set bit (`r = a`), every further round
/// squares `a` and multiplies `r` by it where the bit is set. The last
/// round's bit is the top one, so the result is a product, returned as
/// `__mulsf3` gives it (zero-extended), unless `n` is a power of two: then it
/// is `a`, zero-extended here, and quieted if it is a NaN (an unmultiplied
/// NaN base, `n = 1`; a squaring quiets one too) when `quiet` is set (the
/// negative path passes `false`: `__divsf3` quiets).
#[inline(always)]
fn pow(a: f32, n: u64, quiet: bool) -> u64 {
    if n == 0 {
        return 0x3f80_0000;
    }
    let mut a = a;
    // `m`: the bit of `n` the round takes.
    let mut m = 1u64;
    while n & m == 0 {
        m <<= 1;
        a = mul(a, a);
    }
    m <<= 1;
    if m > n {
        let r = a.to_bits();
        if quiet && r & 0x7fff_ffff > 0x7f80_0000 {
            return (r | 0x40_0000) as u64;
        }
        return r as u64;
    }
    let mut r = a;
    loop {
        a = mul(a, a);
        if n & m != 0 {
            let p = __mulsf3(r, a);
            m <<= 1;
            if m > n {
                return p;
            }
            r = f32::from_bits(p as u32);
        } else {
            m <<= 1;
        }
    }
}

/// `a · b` through `__mulsf3`, as an `f32`.
#[inline(always)]
fn mul(a: f32, b: f32) -> f32 {
    f32::from_bits(__mulsf3(a, b) as u32)
}
