//! The integer-to-f32 core shared by `__floatundisf`, `__floatdisf`,
//! `__floatunsisf` and `__floatsisf`: `u32_bits` for an integer below `2^32`,
//! `u64_bits` for any.
//!
//! Each normalizes its integer by a binary search, one branch over a shift per
//! power of two; the `cold_path` hints keep each step a branch over its shift
//! (without them LLVM turns the two updates into selects).

use core::hint::cold_path;

/// The f32 bits of `0 ≤ x < 2^32`, ORed with `sign` (`0` or `2^31`; `x = 0`
/// gives `0`).
///
/// Normalizes `x` to `[2^31, 2^32)`, the exponent field starting at
/// `157 = 127 + 31 - 1` (the implicit bit of the rounded significand adds the
/// one back) and lowered by one per place, then rounds off the 8 low bits to
/// nearest, ties to even, by adding `0x7F` and the kept lsb; a rounding carry
/// rolls into the exponent field.
#[inline(always)]
pub(crate) fn u32_bits(mut x: u64, sign: u64) -> u64 {
    let mut e = sign | 157 << 23;
    if x < 1 << 16 {
        cold_path();
        x <<= 16;
        e = e.wrapping_sub(16 << 23);
    }
    if x < 1 << 24 {
        cold_path();
        x <<= 8;
        e = e.wrapping_sub(8 << 23);
    }
    if x < 1 << 28 {
        cold_path();
        x <<= 4;
        e = e.wrapping_sub(4 << 23);
    }
    if x < 1 << 30 {
        cold_path();
        x <<= 2;
        e = e.wrapping_sub(2 << 23);
    }
    if x < 1 << 31 {
        cold_path();
        // Only here can `x` be 0 (it is below every threshold).
        if x == 0 {
            return 0;
        }
        x <<= 1;
        e = e.wrapping_sub(1 << 23);
    }
    e.wrapping_add(x.wrapping_add(0x7F).wrapping_add((x >> 8) & 1) >> 8)
}

/// Rounds off the 39 low bits of `x < 2^63` to nearest, ties to even, by
/// adding `2^38 - 1` and the kept lsb.
#[inline(always)]
fn round39(x: u64) -> u64 {
    x.wrapping_add((1 << 38) - 1).wrapping_add((x >> 39) & 1) >> 39
}

/// The f32 bits of the integer `x`, ORed with `sign` (`0` or `2^31`; `x = 0`
/// gives `0`): below `2^31`, [`u32_bits`], else [`u64_hi_bits`].
///
/// The `cold_path` hints only steer the block layout, so that each test is a
/// single `if r1 > imm`: sBPF has no `<` jump, and LLVM materializes the
/// immediate of a `<` test whose taken side is the out-of-line one.
#[inline(always)]
pub(crate) fn u64_bits(x: u64, sign: u64) -> u64 {
    if x > (1 << 31) - 1 {
        cold_path();
        return u64_hi_bits(x, sign);
    }
    u32_bits(x, sign)
}

/// The f32 bits of `2^31 ≤ x < 2^64`, ORed with `sign`.
///
/// From `2^63`, `x` is halved, keeping the dropped bit as a sticky bit (it
/// lies far below the rounding point), and rounded by [`round39`] with the
/// exponent field `189 = 127 + 63 - 1`. Otherwise `x` is normalized to
/// `[2^62, 2^63)` (a shift by `0..=31`), its exponent field starting at `188`
/// and lowered by one per place, and rounded.
#[inline(always)]
fn u64_hi_bits(mut x: u64, sign: u64) -> u64 {
    if x <= i64::MAX as u64 {
        cold_path();
        let mut e = sign | 188 << 23;
        if x < 1 << 47 {
            cold_path();
            x <<= 16;
            e = e.wrapping_sub(16 << 23);
        }
        if x < 1 << 55 {
            cold_path();
            x <<= 8;
            e = e.wrapping_sub(8 << 23);
        }
        if x < 1 << 59 {
            cold_path();
            x <<= 4;
            e = e.wrapping_sub(4 << 23);
        }
        if x < 1 << 61 {
            cold_path();
            x <<= 2;
            e = e.wrapping_sub(2 << 23);
        }
        if x < 1 << 62 {
            cold_path();
            x <<= 1;
            e = e.wrapping_sub(1 << 23);
        }
        return e.wrapping_add(round39(x));
    }
    (sign | 189 << 23).wrapping_add(round39((x >> 1) | (x & 1)))
}
