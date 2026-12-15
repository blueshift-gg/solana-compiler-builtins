//! `__divti3`: i128 / i128 (quotient, truncated toward zero).
//!
//! Payload: `[a: i128][b: i128][expected: i128]`, two slots each.
//!
//! Neither `b == 0` nor `i128::MIN / -1` is exercised: Rust's `/` checks both
//! and panics before it calls `__divti3`. `run` uses `checked_div`, which
//! compiles to the same two tests plus the libcall, and fails the instruction
//! instead of panicking on a malformed payload. Both inputs are covered by the
//! Lean spec (quotient 0 and `i128::MIN`), not by these black-box tests.
//!
//! `__divti3` divides the magnitudes with `__udivti3`, so the scenarios are
//! the `udivmod128` paths (`udivti3::Path`) in each sign combination, plus the
//! magnitude `2^127` of `i128::MIN`. They and the fuzz generator are shared
//! with `modti3`.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u128(), r.u128(), r.u128()) else {
        return false;
    };
    let (a, b) = (a as i128, b as i128);
    if b == 0 || (a == i128::MIN && b == -1) {
        return false;
    }
    // `/` without its zero and overflow tests: they are checked above, before the window,
    // and assumed inside it, so the window holds the libcall alone. The overflow test's cost
    // depends on the operands (it compares `a` with `i128::MIN` only when `b == -1`), which
    // would make the glue differ between scenarios (`make cu-bounds` requires it constant).
    measure(
        mode,
        r,
        (a, b),
        |(a, b)| {
            // SAFETY: checked above; `black_box` passes the values through unchanged
            unsafe { core::hint::assert_unchecked(b != 0 && !(a == i128::MIN && b == -1)) };
            a / b
        },
        expected as i128,
    )
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::udivti3::operands as unsigned_operands,
    crate::{
        host::{encode, rng::Rng, Scenario},
        wire::MODE_EXACT,
    },
};

/// `(name, a, b)`: `b != 0`, and not `i128::MIN / -1`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
pub const CASES: &[(&str, i128, i128)] = &[
    ("pos_pos", 100, 7),
    ("neg_pos", -100, 7),
    ("pos_neg", 100, -7),
    ("neg_neg", -100, -7),
    ("exact_neg", -0x1000_0000_0000_0000_0000_0000_0000, 0x1_0000_0000),
    ("zero_neg", 0, -3),
    ("n_lt_d_neg", -0x1_0000_0000_0000_0000_0000, 0x10_0000_0000_0000_0000_0000_0000),
    ("d_lt_2p32_neg", -0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF),
    ("d_u64_neg", 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF, -0xDE0_B6B3_A764_0000),
    ("q_one_close_neg", -0x1234_5678_9ABC_DEF0_1122_3344_5566_7788, 0x1234_5678_9ABC_DEF0_1122_3344_5566_7787),
    ("q_le_33_bits_neg", -0xAC85_A081_0625_55D6_7C6A_A3A6_40C7, -0xAC85_A081_9378_6CCC_DB21),
    ("q_u64_neg", -0x4000_0000_7FFF_FFFE_FFFF_FFFF_FFFF_FFFF, 0x4000_0000_0000_0000_0001),
    ("divlu_max_corrections_neg", 0x4000_0000_7FFF_FFFE_FFFF_FFFF_FFFF_FFFF, -0x4000_0000_7FFF_FFFF),
    ("min_by_one", i128::MIN, 1),
    ("min_by_two_neg", i128::MIN, -2),
    ("min_by_min", i128::MIN, i128::MIN),
    ("max_by_min", i128::MAX, i128::MIN),
    ("min_by_max", i128::MIN, i128::MAX),
    ("neg_one_by_min", -1, i128::MIN),
    // Costly inputs found by `proof-aid worst divti3`/`modti3` before the bounds were tight:
    // `a < 0` with a zero low half, and the 64-bit quotient path of `__udivti3`/`__umodti3`
    // on the magnitudes (258 and 270 CU in the functions).
    ("worst_cu_div", 0x8086_AB83_179A_E25A_0000_0000_0000_0000_u128 as i128, 0x80_0005_7FFF_FFFF_FFFF_FFF3),
    ("worst_cu_mod", 0x8086_AB83_179A_E25A_0000_0000_0000_0000_u128 as i128, -0x80_0005_7FFF_FFFF_FFFF_FFF3),
    // The costliest inputs (lean/Builtins/{Divti3,Modti3}/Worst.lean), which reach the proved
    // bounds: `a = i128::MIN`, whose magnitude `2^127` is the only one with `n_hi ≥ 2^63`,
    // so the only one that takes the 64-bit quotient path with `clz(d_hi) = 33`. `__divti3`:
    // 259 CU (`__udivti3` 241, the wrapper 18 with `b > 0`); `__modti3`: 271 CU
    // (`__umodti3` 250, the wrapper 21 with `b < 0`).
    ("worst_cu_div_min", i128::MIN, 0x4024_2031_EC2C_A713_651D_06EC),
    ("worst_cu_mod_min", i128::MIN, -0x4024_2031_EC2C_A713_651D_06EC),
];

/// Instruction data for builtin `name` on `a, b` with result `expected`.
#[cfg(not(target_arch = "bpf"))]
pub fn data(name: &str, a: i128, b: i128, expected: i128) -> Vec<u8> {
    let mut payload = Vec::with_capacity(48);
    for v in [a, b, expected] {
        payload.extend_from_slice(&v.to_le_bytes());
    }
    encode(name, MODE_EXACT, &payload)
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    CASES
        .iter()
        .map(|&(name, a, b)| Scenario {
            name,
            data: data("divti3", a, b, a / b),
        })
        .collect()
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (a, b) = operands(rng);
    data("divti3", a, b, a / b)
}

/// Operands for one fuzz iteration: magnitudes on a `udivmod128` path
/// (`udivti3::operands`) that fit (at most `2^127`, so `i128::MIN` is drawn
/// too), with random signs; never `b == 0` or `i128::MIN / -1`.
#[cfg(not(target_arch = "bpf"))]
pub fn operands(rng: &mut Rng) -> (i128, i128) {
    const TOP: u128 = 1 << 127;
    loop {
        let (n, d) = unsigned_operands(rng);
        // Most draws of the wide paths exceed 2^127: halve them instead of
        // discarding (the path may change; any draw is valid).
        let (n, d) = match (n > TOP, d > TOP) {
            (false, false) => (n, d),
            _ if rng.below(2) == 0 => (n >> 1, d >> 1),
            _ => (n.min(TOP), d.min(TOP)),
        };
        if d == 0 {
            continue;
        }
        let sign = |v: u128, neg: bool| {
            if neg {
                (v as i128).wrapping_neg()
            } else {
                v as i128
            }
        };
        let a = sign(n, n == TOP || rng.below(2) == 0);
        let b = sign(d, d == TOP || rng.below(2) == 0);
        if a == i128::MIN && b == -1 {
            continue;
        }
        return (a, b);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cases_are_defined() {
        for &(name, a, b) in CASES {
            assert!(a.checked_div(b).is_some(), "{name}");
        }
    }
}
