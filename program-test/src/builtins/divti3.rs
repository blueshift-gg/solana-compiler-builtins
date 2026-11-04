//! `__divti3`: signed 128-bit quotient; inputs and expected output use two slots each.
//!
//! The timed window calls the symbol directly through a black-boxed function
//! pointer. The checked Rust operator adds input-dependent guards before the call.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(n), Some(d), Some(expected)) = (r.u128(), r.u128(), r.u128()) else {
        return false;
    };
    let builtin: unsafe fn(i128, i128) -> i128 =
        core::hint::black_box(solana_compiler_builtins::__divti3);
    measure(
        mode,
        r,
        (n as i128, d as i128),
        |(n, d)| unsafe { builtin(n, d) },
        expected as i128,
    )
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::udivti3::{data, operands},
    crate::host::{rng::Rng, Scenario},
};

#[cfg(not(target_arch = "bpf"))]
pub(super) const CASES: &[(&str, i128, i128)] = &[
    ("zero_divisor", -0x64, 0),
    ("min_over_neg_one", i128::MIN, -1),
    ("pos_pos", 0x64, 0x7),
    ("neg_pos", -0x64, 0x7),
    ("pos_neg", 0x64, -0x7),
    ("neg_neg", -0x64, -0x7),
    ("min_over_one", i128::MIN, 0x1),
    ("min_over_two", i128::MIN, 0x2),
    ("min_over_three", i128::MIN, 0x3),
    ("min_over_min", i128::MIN, i128::MIN),
    ("min_over_max", i128::MIN, i128::MAX),
    ("max_over_min", i128::MAX, i128::MIN),
    ("max_over_neg_one", i128::MAX, -0x1),
    (
        "near_min_over_neg_one",
        -0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF,
        -0x1,
    ),
    ("neg_one_over_max", -0x1, i128::MAX),
    (
        "large_neg_over_small_pos",
        -0xC_9F2C_9CD0_4674_EDEA_4000_0000,
        0xDE0_B6B3_A764_0000,
    ),
    (
        "neg_over_wide_pos",
        -0x10_0000_0000_0000_0000_0000_0005,
        0x1_0000_0000_0000_0001,
    ),
    ("min_over_wide_neg", i128::MIN, -0x1_0000_0000_0000_0000),
    (
        "wide_over_wide_neg",
        0x8000_0000_0000_0000_0000_0001,
        -0x8000_0000_0000_0000_0000_0000,
    ),
];

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    CASES
        .iter()
        .map(|&(name, n, d)| {
            let expected = if d == 0 { 0 } else { n.wrapping_div(d) };
            Scenario {
                name,
                data: data("divti3", n as u128, d as u128, expected as u128),
            }
        })
        .collect()
}

#[cfg(not(target_arch = "bpf"))]
pub(super) fn signed_operands(rng: &mut Rng) -> (i128, i128) {
    loop {
        let (n, d) = operands(rng);
        let (mut n, mut d) = (n as i128, d as i128);
        if rng.bool() {
            n = n.wrapping_neg();
        }
        if rng.bool() {
            d = d.wrapping_neg();
        }
        if d != 0 && (n != i128::MIN || d != -1) {
            return (n, d);
        }
    }
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (n, d) = signed_operands(rng);
    data("divti3", n as u128, d as u128, (n / d) as u128)
}
