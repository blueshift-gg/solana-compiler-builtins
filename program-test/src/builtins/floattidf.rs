//! `__floattidf`: i128 to f64 (`a as f64`), round to nearest, ties to even.
//!
//! Payload: `[a: i128][expected: u64]`, three slots; `expected` is the host's
//! `a as f64`, compared with the whole of `r0`. `run` calls the
//! symbol through a black-boxed function pointer that takes the `i128` in
//! `r1` (low half) and `r2` (high half), as LLVM's callers pass it, and
//! returns the register as `u64`.
//!
//! `neg_exact_2p64` (`-2^64`) takes the longest path: the negation with a zero low half,
//! every step of the high word's normalization, and no sticky bit (the proved bound,
//! `make cu-bounds`).

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floattidf(a: u128) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u128(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u128) -> u64 = core::hint::black_box(__floattidf);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::fromi128::{data as payload, draw_round_u128},
    crate::host::{rng::Rng, Scenario},
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: i128) -> Vec<u8> {
    payload("floattidf", a as u128, (a as f64).to_bits())
}

/// `(scenario name, a, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, i128, u64)> {
    vec![
        ("zero", 0, 0x0000_0000_0000_0000),
        ("one", 1, 0x3FF0_0000_0000_0000),
        ("neg_one", -1, 0xBFF0_0000_0000_0000),
        ("small", 3, 0x4008_0000_0000_0000),
        ("neg_small", -3, 0xC008_0000_0000_0000),
        ("neg_u64_max", -(u64::MAX as i128), 0xC3F0_0000_0000_0000),
        ("neg_exact_2p64", -(1 << 64), 0xC3F0_0000_0000_0000),
        ("neg_hi_one_tie_sticky", -((1 << 64) + (1 << 11) + 1), 0xC3F0_0000_0000_0001),
        ("neg_hi_one_tie_odd", -((1 << 64) + (3 << 11)), 0xC3F0_0000_0000_0002),
        ("hi_one_tie_even", (1 << 64) + (1 << 11), 0x43F0_0000_0000_0000),
        ("neg_hi_mid", -0x0012_3456_789A_BCDE_F012_3456, 0xC532_3456_789A_BCDF),
        ("max", i128::MAX, 0x47E0_0000_0000_0000),
        ("min", i128::MIN, 0xC7E0_0000_0000_0000),
        ("neg_max", -i128::MAX, 0xC7E0_0000_0000_0000),
        ("neg_top_tie_sticky_lo", -((1 << 126) + (1 << 73) + 1), 0xC7D0_0000_0000_0001),
        ("neg_top_tie_even", -((1 << 126) + (1 << 73)), 0xC7D0_0000_0000_0000),
        ("neg_carry_binade", -((1 << 100) - 1), 0xC630_0000_0000_0000),
        ("neg_mid_tie", -((1 << 88) + (1 << 64)), 0xC570_0000_1000_0000),
        ("neg_mid_sticky", -((1 << 88) + (1 << 64) + 1), 0xC570_0000_1000_0000),
        ("neg_lo_bit_sticky", -((1 << 89) + (1 << 65) + (1 << 31)), 0xC580_0000_1000_0000),
        ("neg_hi_small_sticky", -((5 << 64) + 0x8000_0000_0000_0001), 0xC416_0000_0000_0000),
        ("neg_low_half_only", -0x8000_0000_0000_0000, 0xC3E0_0000_0000_0000),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a, _)| Scenario {
            name,
            data: data(a),
        })
        .collect()
}

/// `draw_round_u128` near f64's rounding points, either sign; the expected
/// result is the host's `a as f64`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = draw_round_u128(rng, 53) as i128;
    data(if rng.below(2) == 0 {
        a
    } else {
        a.wrapping_neg()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!((a as f64).to_bits(), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
