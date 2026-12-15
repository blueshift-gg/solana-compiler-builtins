//! `__floatuntidf`: u128 to f64 (`a as f64`), round to nearest, ties to even.
//!
//! Payload: `[a: u128][expected: u64]`, three slots; `expected` is the host's
//! `a as f64`, compared with the whole of `r0`. `run` calls the
//! symbol through a black-boxed function pointer that takes the `u128` in
//! `r1` (low half) and `r2` (high half), as LLVM's callers pass it, and
//! returns the register as `u64`.
//!
//! `exact_2p64` (`hi = 1`, `lo = 0`) takes the longest path: every step of the high
//! word's normalization, and no sticky bit (the proved bound, `make cu-bounds`).

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __floatuntidf(a: u128) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.u128(), r.u64()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(u128) -> u64 = core::hint::black_box(__floatuntidf);
    measure(mode, r, a, move |a| unsafe { conv(a) }, expected)
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::fromi128::{data as payload, draw_round_u128},
    crate::host::{rng::Rng, Scenario},
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: u128) -> Vec<u8> {
    payload("floatuntidf", a, (a as f64).to_bits())
}

/// `(scenario name, a, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, u128, u64)> {
    vec![
        ("zero", 0, 0x0000_0000_0000_0000),
        ("one", 1, 0x3FF0_0000_0000_0000),
        ("small", 3, 0x4008_0000_0000_0000),
        ("u64_max", u64::MAX as u128, 0x43F0_0000_0000_0000),
        ("exact_2p63", 1 << 63, 0x43E0_0000_0000_0000),
        ("tie_even_lo", (1 << 53) + 1, 0x4340_0000_0000_0000),
        ("exact_2p64", 1 << 64, 0x43F0_0000_0000_0000),
        ("hi_one_sticky", (1 << 64) + 1, 0x43F0_0000_0000_0000),
        ("hi_one_tie_even", (1 << 64) + (1 << 11), 0x43F0_0000_0000_0000),
        ("hi_one_tie_sticky", (1 << 64) + (1 << 11) + 1, 0x43F0_0000_0000_0001),
        ("hi_one_tie_odd", (1 << 64) + (3 << 11), 0x43F0_0000_0000_0002),
        ("hi_mid", 0x0012_3456_789A_BCDE_F012_3456, 0x4532_3456_789A_BCDF),
        ("top_tie_even", (1 << 127) + (1 << 74), 0x47E0_0000_0000_0000),
        ("top_tie_sticky_lo", (1 << 127) + (1 << 74) + 1, 0x47E0_0000_0000_0001),
        ("top_below_half", (1 << 127) + (1 << 74) - 1, 0x47E0_0000_0000_0000),
        ("carry_binade", (1 << 100) - 1, 0x4630_0000_0000_0000),
        ("max", u128::MAX, 0x47F0_0000_0000_0000),
        ("hi_small_sticky", (5 << 64) + 0x8000_0000_0000_0001, 0x4416_0000_0000_0000),
        ("mid_tie", (1 << 88) + (1 << 64), 0x4570_0000_1000_0000),
        ("mid_sticky", (1 << 88) + (1 << 64) + 1, 0x4570_0000_1000_0000),
        ("hi_tie", (1 << 120) + (1 << 96), 0x4770_0000_1000_0000),
        ("hi_sticky", (1 << 120) + (1 << 96) + 1, 0x4770_0000_1000_0000),
        ("lo_bit_sticky", (1 << 89) + (1 << 65) + (1 << 31), 0x4580_0000_1000_0000),
        ("edge_2p89_below", (1 << 89) - 1, 0x4580_0000_0000_0000),
        ("exact_2p89", 1 << 89, 0x4580_0000_0000_0000),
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

/// `draw_round_u128` near f64's rounding points; the expected
/// result is the host's `a as f64`.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    data(draw_round_u128(rng, 53))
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
