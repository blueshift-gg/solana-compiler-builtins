use core::hint::cold_path;

const ABS: u64 = 0x7FFF_FFFF;
const INF: u64 = 0x7F80_0000;
const QUIET: u64 = 0x40_0000;
const IMPLICIT: u64 = 0x80_0000;
const FRAC: u64 = 0x7F_FFFF;

/// f32 addition, round to nearest, ties to even. Only the low 32 bits of the
/// argument registers are read; the result is zero-extended.
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __addsf3(a: f32, b: f32) -> u64 {
    let a = a.to_bits() as u64;
    let b = b.to_bits() as u64;
    let sub = (a ^ b) > ABS;
    let a_abs = a & ABS;
    let b_abs = b & ABS;
    // `x` the operand of larger magnitude, `y` the other.
    let (x, y) = if a_abs < b_abs { (b, a) } else { (a, b) };
    let x_abs = x & ABS;
    let y_abs = y & ABS;
    let sign = x ^ x_abs;
    // `x` is zero (so both are), infinite or NaN.
    if x_abs == 0 || x_abs >= INF {
        cold_path();
        if x_abs > INF {
            return x_abs | QUIET;
        }
        if x_abs == INF {
            return if y_abs == INF && sub { INF | QUIET } else { x };
        }
        // `±0 + ±0`: `-0` only for two `-0`.
        return if sub { 0 } else { x };
    }
    let ex = x_abs >> 23;
    let mut ey = y_abs >> 23;
    let mut my = y_abs & FRAC;
    if ey <= 1 {
        cold_path();
        if ex <= 1 {
            // Both below `2^-125`: the value is the pattern times `2^-149`.
            // The difference is exact; the sum is too below `2^24`, and
            // above it is halved, rounding to nearest even, into exponent 2.
            if sub {
                let r = x_abs.wrapping_sub(y_abs);
                return if r == 0 { 0 } else { sign | r };
            }
            let s = x_abs.wrapping_add(y_abs);
            if s < 1 << 24 {
                return sign | s;
            }
            return sign | (s.wrapping_add((s >> 1) & 1) >> 1).wrapping_add(1 << 23);
        }
        if ey == 0 {
            ey = 1;
        } else {
            my |= IMPLICIT;
        }
    } else {
        my |= IMPLICIT;
    }
    let d = ex.wrapping_sub(ey);
    if d > 25 {
        cold_path();
        return sign | x_abs;
    }
    let big = ((x_abs & FRAC) | IMPLICIT) << 38;
    let small = (my << 38).wrapping_shr(d as u32);
    let mut e = ex << 23;
    let mut z = if sub {
        big.wrapping_sub(small)
    } else {
        big.wrapping_add(small)
    };
    if z < 1 << 60 {
        // Cancellation: `y > x/2`, so the difference is exact (Sterbenz).
        cold_path();
        if z == 0 {
            return 0;
        }
        if z < 1 << 50 {
            cold_path();
            z <<= 13;
            e = e.wrapping_sub(13 << 23);
        }
        if z < 1 << 57 {
            cold_path();
            z <<= 6;
            e = e.wrapping_sub(6 << 23);
        }
        if z < 1 << 60 {
            cold_path();
            z <<= 3;
            e = e.wrapping_sub(3 << 23);
        }
        if z < 1 << 61 {
            cold_path();
            z <<= 2;
            e = e.wrapping_sub(2 << 23);
        }
        if z < 1 << 62 {
            cold_path();
            z <<= 1;
            e = e.wrapping_sub(1 << 23);
        }
        if (e as i64) < 0 {
            cold_path();
            // The exponent field `ex - s` is negative, so the result is
            // below `2^-126`, a multiple of `2^-149` (both operands are), and
            // `z` shifted right by `39 - (ex - s)`, in `40..=63`, exactly.
            return sign | z.wrapping_shr(39i64.wrapping_sub((e as i64) >> 23) as u32);
        }
        return sign | e.wrapping_add(z >> 39);
    }
    if z < 1 << 61 {
        cold_path();
        z <<= 2;
        e = e.wrapping_sub(2 << 23);
    }
    if z < 1 << 62 {
        cold_path();
        z <<= 1;
        e = e.wrapping_sub(1 << 23);
    }
    let r = e.wrapping_add(z.wrapping_add((1 << 38) - 1).wrapping_add((z >> 39) & 1) >> 39);
    if r >= INF {
        cold_path();
        return sign | INF;
    }
    sign | r
}
