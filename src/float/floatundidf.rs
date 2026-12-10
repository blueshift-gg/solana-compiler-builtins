#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[cfg_attr(target_arch = "bpf", unsafe(no_mangle))]
pub extern "C" fn __floatundidf(i: u64) -> f64 {
    let significand_bits: u32 = 52;
    let exponent_bits: u32 = 11;
    let bits: u32 = 64;

    if i == 0 {
        return f64::from_bits(0);
    }

    let n = i.leading_zeros();
    let i_m = i.wrapping_shl(n);
    let m_base = i_m >> exponent_bits;
    let dropped = i_m << (significand_bits + 1);

    let adj = dropped.wrapping_sub((dropped >> (bits - 1)) & !m_base) >> (bits - 1);
    let m = m_base.wrapping_add(adj);

    let e = 1085u64.wrapping_sub(n as u64);

    f64::from_bits((e << significand_bits).wrapping_add(m))
}
