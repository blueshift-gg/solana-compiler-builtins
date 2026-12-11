/// `∛x` in f32, correctly rounded (nearest; a cube root is never a tie), with
/// `cbrt(-x) = -cbrt(x)`. `±0` and `±∞` come back unchanged and a NaN comes
/// back quieted. Only the low half of the argument register is read, and the
/// result is the `f32`'s bits, zero-extended (callers take a softened `float`
/// libcall result as `zeroext`, which an `f32` return type would not promise),
/// so the function returns `u64`.
///
/// A nonzero finite `|x|` is `w · 2^(3q - 238)` with `2^39 ≤ w < 2^42`: a
/// normal `x` (biased exponent `e`) has `t = e + 23 = 3q + ρ` and its
/// significand shifted up by `ρ + 16`; a subnormal one has its fraction
/// shifted up by 19 and then by a multiple of 3, `q = 7` less one per 3.
/// `W = w · 2^33` has the cube root `∛|x| · 2^(76 - q)` in `[2^24, 2^25)`:
///
/// * the seed `w / (3·12288²) + 8192` (the tangent of `∛w` at `12288³`) and
///   three integer Newton steps `y ↦ (2y + w / y²) / 3` give `⌊∛w⌋` or one
///   more;
/// * one Newton step for `∛W` from `y · 2^11`, `(y·2^12 + (w·2^11) / y²) / 3`
///   (`W / (y·2^11)² = w·2^11 / y²`), gives `⌊∛W⌋` or one more, and the sign
///   of `W - y³`, exact mod `2^64` as it is below `2^52` either way, takes
///   one off if it is over;
/// * `(⌊∛W⌋ + 1) >> 1` is the 24-bit significand rounded to nearest (`∛W`
///   is never an odd integer, `W` being even), a carry to `2^24` rolling into
///   the exponent field `q + 76`.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn cbrtf(x: f32) -> u64 {
    let rep = x.to_bits();
    let e = ((rep >> 23) & 0xff) as u64;
    let m = (rep & 0x7f_ffff) as u64;
    let mut w;
    let mut q;
    if e.wrapping_sub(1) < 254 {
        let t = e.wrapping_add(23);
        q = t / 3;
        // `t - 3q + 16 = 16 + t mod 3 < 64`: the unchecked shift compiles the
        // same with and without overflow checks (a plain `<<` masks without them).
        let s = t.wrapping_sub(q.wrapping_mul(3)).wrapping_add(16) as u32;
        w = unsafe { (m | 1 << 23).unchecked_shl(s) };
    } else {
        // `±0`, subnormal, `±∞` or NaN.
        core::hint::cold_path();
        if e != 0 || m == 0 {
            if m == 0 {
                return rep as u64;
            }
            return (rep | 1 << 22) as u64;
        }
        w = m << 19;
        q = 7;
        if w < 1 << 30 {
            core::hint::cold_path();
            w <<= 12;
            q = q.wrapping_sub(4);
        }
        if w < 1 << 36 {
            core::hint::cold_path();
            w <<= 6;
            q = q.wrapping_sub(2);
        }
        if w < 1 << 39 {
            core::hint::cold_path();
            w <<= 3;
            q = q.wrapping_sub(1);
        }
    }
    let mut y = (w / 452_984_832).wrapping_add(8192);
    y = (y.wrapping_add(y).wrapping_add(w / y.wrapping_mul(y))) / 3;
    y = (y.wrapping_add(y).wrapping_add(w / y.wrapping_mul(y))) / 3;
    y = (y.wrapping_add(y).wrapping_add(w / y.wrapping_mul(y))) / 3;
    let z = ((y << 12).wrapping_add((w << 11) / y.wrapping_mul(y))) / 3;
    let d = (w << 33).wrapping_sub(z.wrapping_mul(z).wrapping_mul(z));
    let z = z.wrapping_add((d as i64 >> 63) as u64);
    ((q.wrapping_add(76) << 23).wrapping_add(z.wrapping_add(1) >> 1)) | (rep & 0x8000_0000) as u64
}
