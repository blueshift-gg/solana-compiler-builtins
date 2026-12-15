//! The f32 IEEE 754-2019 minimum and maximum operations (`fminimum_numf`,
//! `fmaximum_numf`, `fminimumf`, `fmaximumf`), on the bit patterns, as
//! `minmax.rs` does for f64: `-0 < +0` on every non-NaN pair, and a NaN
//! result is the quiet NaN `f32::NAN` whatever the operands' payloads.
//!
//! An f32 argument travels in the low half of a 64-bit register, and the
//! caller may leave anything in the high half. So the operands are taken as
//! `bits << 32` (`hi`): the high half of a `u64`, whose signed order is the
//! `i32` order of the pattern, with no mask or sign extension.
//!
//! The result must come back zero-extended (LLVM's callers use a softened
//! `float` libcall result as `zeroext`, unmasked). LLVM's BPF backend returns
//! an `f32` any-extended, and with an `f32` return type it folds
//! `(bits << 32) >> 32` back into the argument register, high half and all.
//! So the four functions return the register as a `u64`, the key shifted
//! back down (`lo`): the same `r0` an `f32` return would be, with the
//! high half zero by construction. (The symbol is resolved by name only, so
//! the C prototype `float fminimumf(float, float)` is unaffected.)

/// The bits of `a` in the high half of a `u64`.
#[inline(always)]
pub(crate) fn hi(a: f32) -> u64 {
    (a.to_bits() as u64) << 32
}

/// The f32 in the high half of `p`, as a zero-extended register.
#[inline(always)]
pub(crate) fn lo(p: u64) -> u64 {
    p >> 32
}

/// `f32::NAN`, zero-extended.
pub(crate) const NAN: u64 = 0x7FC0_0000;

/// Whether the f32 in the high half of `p` is a NaN: the bits below the sign
/// exceed the infinity's (shifted out of the sign, so one constant serves
/// both operands).
#[inline(always)]
pub(crate) fn is_nan(p: u64) -> bool {
    p << 1 > 0xFF00_0000_0000_0000
}

/// `p` if `p < q`, else `q`, for the non-NaN f32s in the high halves of `p`,
/// `q` (`-0 < +0`), as `minmax::pick_lt`: as signed integers, `p < q` when
/// `p <s q` and `q` is nonnegative, or when `q <s p` and `p` is negative.
#[inline(always)]
pub(crate) fn pick_lt(p: u64, q: u64, a: u64, b: u64) -> u64 {
    let (x, y) = (p as i64, q as i64);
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
