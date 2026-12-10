#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __fixunsdfdi(f: f64) -> u64 {
    let significand_bits: u32 = 52;

    let one_rep: u64 = 0x3FF0_0000_0000_0000; // 1.0f64.to_bits()
    let exponent_mask: u64 = 0x7FF0_0000_0000_0000;
    let int_max_rep: u64 = 1087u64 << significand_bits;

    let fbits = f.to_bits();

    if fbits < one_rep {
        0
    } else if fbits < int_max_rep {
        let m_base = fbits << (64 - significand_bits - 1);
        let m = (1u64 << 63) | m_base;
        // `s <= 63`: the biased exponent is at least 1023 here.
        let s = 1086u32.wrapping_sub((fbits >> significand_bits) as u32);
        unsafe { m.unchecked_shr(s) }
    } else if fbits <= exponent_mask {
        u64::MAX
    } else {
        0
    }
}
