use super::floatunsidf::u32_bits;
use core::hint::cold_path;

#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatdidf(i: i64) -> f64 {
    // `|i|` (at most 2^63) and the sign, as the bit 11 of the exponent field
    // base `e` that lands on the sign bit of `e << 52`.
    let mut x = i as u64;
    let mut e: u64 = 0;
    if i < 0 {
        cold_path();
        x = x.wrapping_neg();
        e = 2048;
    }
    let mut h = x >> 32;
    if h == 0 {
        // At most 32 significant bits: exact, as in `__floatunsidf` (0 too).
        return f64::from_bits(u32_bits(x, e.wrapping_add(1053)));
    }
    // `2^32 <= x <= 2^63`: normalize the high word `h` to bit 31 by a binary
    // search, counting the shift `n` (`cold_path`: see `u32_bits`).
    let mut n: u32 = 0;
    if h < 1 << 16 {
        cold_path();
        h <<= 16;
        n = n.wrapping_add(16);
    }
    if h < 1 << 24 {
        cold_path();
        h <<= 8;
        n = n.wrapping_add(8);
    }
    if h < 1 << 28 {
        cold_path();
        h <<= 4;
        n = n.wrapping_add(4);
    }
    if h < 1 << 30 {
        cold_path();
        h <<= 2;
        n = n.wrapping_add(2);
    }
    if h < 1 << 31 {
        cold_path();
        n = n.wrapping_add(1);
    }
    // `x << n` has its top bit on bit 63, and is even (`n = 0` only for
    // `x = 2^63`): halving it is exact and puts the top bit on bit 62.
    let x = (x << n) >> 1;
    // Round to nearest, ties to even: the significand is `x >> 10` (implicit
    // bit included), the dropped bits are `x mod 2^10`; adding `0x1ff` plus
    // the significand's lowest bit carries into bit 10 exactly when they
    // exceed half an ulp, or equal it with an odd significand. `x < 2^63`,
    // so the sum does not overflow. A carry out of the significand
    // (`m = 2^53`) rolls into the exponent field.
    let m = x.wrapping_add(0x1ff + ((x >> 10) & 1)) >> 10;
    let e = e.wrapping_add(1085).wrapping_sub(n as u64);
    f64::from_bits((e << 52).wrapping_add(m))
}
