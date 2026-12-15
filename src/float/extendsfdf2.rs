/// f32 to f64, exact. A NaN keeps its payload (shifted into the binary64 fraction).
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __extendsfdf2(a: f32) -> f64 {
    let rep = a.to_bits();
    let abs = rep & 0x7FFF_FFFF;
    let sign = ((rep ^ abs) as u64) << 32;
    let bits = if abs >= 0x0080_0000 {
        // Normal, infinite or NaN: rebias the exponent (by 1023 - 127, or to 2047).
        let rebias: u64 = if abs >= 0x7F80_0000 {
            0x7000 << 48
        } else {
            0x3800 << 48
        };
        ((abs as u64) << 29).wrapping_add(rebias)
    } else if abs != 0 {
        // Subnormal: shift the leading bit to bit 23 (`k` places), as a normal
        // significand of exponent `1 - k`.
        let mut m = abs as u64;
        let mut k: u64 = 0;
        if m < 1 << 12 {
            core::hint::cold_path();
            m <<= 12;
            k = k.wrapping_add(12);
        }
        if m < 1 << 18 {
            core::hint::cold_path();
            m <<= 6;
            k = k.wrapping_add(6);
        }
        if m < 1 << 21 {
            core::hint::cold_path();
            m <<= 3;
            k = k.wrapping_add(3);
        }
        if m < 1 << 22 {
            core::hint::cold_path();
            m <<= 2;
            k = k.wrapping_add(2);
        }
        if m < 1 << 23 {
            core::hint::cold_path();
            m <<= 1;
            k = k.wrapping_add(1);
        }
        (m << 29).wrapping_add(0x3800 << 48).wrapping_sub(k << 52)
    } else {
        0
    };
    f64::from_bits(bits | sign)
}
