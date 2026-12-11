//! `__udivti3`: u128 / u128 (quotient).
//!
//! Payload: `[n: u128][d: u128][expected: u128]`, two slots each.
//!
//! Division by zero is never exercised: Rust's `/` checks for a zero divisor
//! and panics before it calls `__udivti3`, so neither the scenarios nor the
//! fuzz generator produce `d == 0`. `run` uses `checked_div`, which compiles to
//! the same zero test plus the libcall, and fails the instruction instead of
//! panicking if a malformed payload carries `d == 0`. The zero-divisor path is
//! covered by the Lean spec, not by these black-box tests.
//!
//! The scenarios and the fuzz generator are shared with `umodti3`: both
//! builtins are `udivmod128` underneath, so their names are the paths through
//! it (see [`Path`]).

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(n), Some(d), Some(expected)) = (r.u128(), r.u128(), r.u128()) else {
        return false;
    };
    // `checked_*` is the zero test `/` emits plus the libcall, without the
    // panic path; it is inside the measured window like in user code.
    measure(mode, r, (n, d), |(n, d)| n.checked_div(d), Some(expected))
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{encode, rng::Rng, Scenario},
    wire::MODE_EXACT,
};

/// `(name, n, d, n / d, n % d)`. The named rows pin one `udivmod128` path each;
/// `vec_NN` are the remaining vectors of the former `test_udivmodti3`, numbered
/// by their position there. Quotient and remainder are kept as known answers
/// and checked against the host in `tests::known_answers`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
pub const CASES: &[(&str, u128, u128, u128, u128)] = &[
    ("both_u64", 0x64, 0x7, 0xE, 0x2),
    ("vec_02", 0xFFFF_FFFF_FFFF_FFFF, 0x3, 0x5555_5555_5555_5555, 0x0),
    ("vec_03", 0x10_0000_0000_0000_0000_0000_3039, 0x3E8, 0x418_9374_BC6A_7EF9_DB22_D0F1, 0x2D1),
    ("d_lt_2p32", u128::MAX, 0xFFFF_FFFF, 0x1_0000_0001_0000_0001_0000_0001, 0x0),
    ("d_u64", u128::MAX, 0xDE0_B6B3_A764_0000, 0x12_725D_D1D2_43AB_A0E7, 0x532_DF79_74C3_FFFF),
    ("q_u64_estimate", 0x8000_0000_0000_0001_0000_0000_0000_0005, 0x1_0000_0000_0000_0001, 0x8000_0000_0000_0000, 0x8000_0000_0000_0005),
    ("vec_07", u128::MAX, u128::MAX, 0x1, 0x0),
    ("n_lt_d", 0x1_0000_0000_0000_0000_0000, 0x10_0000_0000_0000_0000_0000_0000, 0x0, 0x1_0000_0000_0000_0000_0000),
    ("vec_09", u128::MAX, 0x1, u128::MAX, 0x0),
    ("q_u64_max", u128::MAX, 0x1_0000_0000_0000_0000, 0xFFFF_FFFF_FFFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF),
    ("vec_11", 0x1_8EE9_0FF6_C373_E0EE_4E3F_0AD2, 0xDB4_DA5F_49F8_B478, 0x1D_1A94_9D8C, 0xCD9_8CBF_CE2E_C132),
    ("vec_12", 0x8000_0000_0000_0000_0000_0001, 0x8000_0000_0000_0000_0000_0000, 0x1, 0x1),
    ("vec_13", 0x8000_0000_0000_0000_0000_0000, 0x8000_0000_0000_0000_0000_0000, 0x1, 0x0),
    ("vec_14", 0x1234_5678_9ABC_DEF0_1122_3344_5566_7788, 0x1234_5678_9ABC_DEF0_1122_3344_5566_7787, 0x1, 0x1),
    ("q_one_close", u128::MAX, u128::MAX - 1, 0x1, 0x1),
    ("vec_16", u128::MAX, 0x8000_0000_0000_0000_0000_0000_0000_0000, 0x1, 0x7FFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF),
    ("q_le_33_bits", 0xAC85_A081_0625_55D6_7C6A_A3A6_40C7, 0xAC85_A081_9378_6CCC_DB21, 0xFFFF_FFFF, 0x1F32_898B_34C2_1073_1BE8),
    ("q_33_bits_boundary", 0x33B_2E3C_A30B_AE79_87D0_803C_E7FF_FFFF, 0x33B_2E3C_9FD0_803C_E800_0000, 0x1_0000_0000, 0x33B_2E3C_9FD0_803C_E7FF_FFFF),
    // One scenario per correction loop at its maximum count (see `tests::corrections`).
    ("q33_max_corrections", 0xFFFF_FFFF_FFFF_FFFB_FFFF_FFFF_FFFF_FFFF, 0x8000_0000_0000_0000_0000_0000, 0x1_FFFF_FFFF, 0x7FFF_FFFB_FFFF_FFFF_FFFF_FFFF),
    ("divlu_q1_max_corrections", 0x4000_0000_5FFF_FFFE_C000_0000_8000_0000, 0x4000_0000_7FFF_FFFF, 0xFFFF_FFFF_8000_0000, 0x0),
    ("divlu_q0_max_corrections", 0x3FFF_FFFF_FFFF_FFFE_0000_0001, 0x4000_0000_7FFF_FFFF, 0xFFFF_FFFD, 0x4000_0000_7FFF_FFFE),
    ("divlu_max_corrections", 0x4000_0000_7FFF_FFFE_FFFF_FFFF_FFFF_FFFF, 0x4000_0000_7FFF_FFFF, 0xFFFF_FFFF_FFFF_FFFF, 0x4000_0000_7FFF_FFFE),
    // The most CUs an adversarial search found (both on the `QU64` path): the first is the
    // worst input for `__udivti3` (241 CU in the function), the second for `__umodti3` (247).
    // Kept as regression scenarios; the proved worst inputs are `proved_worst_*` below.
    ("worst_cu_udiv", 0xFB60_C9BC_A195_3ABB_69D3_CC6D_5BC6_93B2, 0x4FCB_3349_FD35_0477_EB19_5AD3, 0x3_267D_3373, 0x4FBF_E418_5E5F_4763_0743_BDE9),
    ("worst_cu_umod", 0xE770_657D_EAEE_0D6E_5B9D_A726_184E_4582, 0x4CB7_C540_7E6C_D88B_5FE0_EC7E, 0x3_044A_1FCF, 0x1F8D_F67E_0DF5_ADA7_005F_C9A0),
    // The worst inputs (both on the `QU64` path), proved worst in
    // lean/Builtins/Udivti3/Worst.lean and Umodti3/Worst.lean: the first takes 244 CU in
    // `__udivti3`, the second 253 in `__umodti3`, the proved (tight) bounds.
    ("proved_worst_udiv", 0xFFFD_074D_BFA6_D798_4E7D_786A_2AF6_9FBF, 0x4000_0007_7FFF_FFFF_F047_F4C1, 0x3_FFF4_1CBF, 0xD5C_EA89_7F8D_E7C0),
    ("proved_worst_umod", 0xFFFF_FFFC_BFFF_FFEA_2DCB_06DF_3076_19A0, 0x4000_0000_7FFF_FFFD_1CA4_F0DB, 0x3_FFFF_FFEB, 0x3B37_4336_89FD_DB97),
    ("vec_19", 0x20_0000_0000_0000_0000_0000_6079, 0x10_0000_0000_0000_0000_0000_3039, 0x2, 0x7),
    ("vec_20", 0x2468_ACF1_0000_0000_0000_0000, 0x1234_5678_FFFF_FFFF_FFFF_FFFF, 0x1, 0x1234_5678_0000_0000_0000_0001),
    ("vec_21", 0x2468_ACF1_FFFF_FFFF_FFFF_FFFF, 0x1234_5678_FFFF_FFFF_FFFF_FFFF, 0x2, 0x1),
    ("vec_22", u128::MAX, 0x8000_0000_0000_0000_0000_0001, 0x1_FFFF_FFFF, 0x7FFF_FFFF_FFFF_FFFE_0000_0000),
    ("vec_23", 0xFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF, 0x80_0000_0000_0000_0000_0003, 0x1_FFFF_FFFF, 0x7F_FFFF_FFFF_FFFA_0000_0002),
    ("vec_24", 0x100_0000_0000_0000_0000_0000_0000_0000, 0x80_0000_0000_0000_0000_0003, 0x1_FFFF_FFFF, 0x7F_FFFF_FFFF_FFFA_0000_0003),
    ("vec_25", 0x100_0000_0000_0000_0000_0000_0000_0000, 0x80_0000_0000_0000_0000_0000, 0x2_0000_0000, 0x0),
];

/// Instruction data for builtin `name` dividing `n` by `d`.
#[cfg(not(target_arch = "bpf"))]
pub fn data(name: &str, n: u128, d: u128, expected: u128) -> Vec<u8> {
    let mut payload = Vec::with_capacity(48);
    for v in [n, d, expected] {
        payload.extend_from_slice(&v.to_le_bytes());
    }
    encode(name, MODE_EXACT, &payload)
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    CASES
        .iter()
        .map(|&(name, n, d, q, _)| Scenario {
            name,
            data: data("udivti3", n, d, q),
        })
        .collect()
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (n, d) = operands(rng);
    data("udivti3", n, d, n / d)
}

/// The paths through `udivmod128` (`src/int/udivmod128.rs`), in source order.
#[cfg(not(target_arch = "bpf"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Path {
    /// `d_hi == 0`, `n_hi == 0`: one native u64 division.
    BothU64,
    /// `d_hi == 0`, `d < 2^32`: four 32-bit digit steps.
    DLt2p32,
    /// `d_hi == 0`, `d >= 2^32`: `divlu_norm`.
    DU64,
    /// `d_hi != 0`, `n < d`: quotient 0.
    NLtD,
    /// `d_hi != 0`, close operands with quotient 1: one subtraction.
    QOne,
    /// `d_hi != 0`, at most 33 quotient bits: one native division plus fix-up.
    Q33,
    /// `d_hi != 0`, up to 64 quotient bits: normalized `divlu_norm` estimate.
    QU64,
}

#[cfg(not(target_arch = "bpf"))]
impl Path {
    pub const ALL: [Path; 7] = [
        Path::BothU64,
        Path::DLt2p32,
        Path::DU64,
        Path::NLtD,
        Path::QOne,
        Path::Q33,
        Path::QU64,
    ];

    /// The path `udivmod128(n, d)` takes; mirrors its branches (`d != 0`).
    pub fn of(n: u128, d: u128) -> Path {
        let (n_hi, d_hi, d_lo) = ((n >> 64) as u64, (d >> 64) as u64, d as u64);
        if d_hi == 0 {
            return if n_hi == 0 {
                Path::BothU64
            } else if d_lo >> 32 == 0 {
                Path::DLt2p32
            } else {
                Path::DU64
            };
        }
        if d > n {
            return Path::NLtD;
        }
        if n_hi - d_hi <= d_hi.wrapping_add(1) && n - d < d {
            return Path::QOne;
        }
        let s = d_hi.leading_zeros();
        if s <= 32 || n_hi >> (96 - s) == 0 {
            Path::Q33
        } else {
            Path::QU64
        }
    }
}

/// A value with exactly `k` significant bits, `k` uniform in `lo..=hi`.
#[cfg(not(target_arch = "bpf"))]
fn bits(rng: &mut Rng, lo: u32, hi: u32) -> u128 {
    let k = lo + rng.below(u64::from(hi - lo + 1)) as u32;
    match k {
        0 => 0,
        k => rng.u128() >> (128 - k) | 1 << (k - 1),
    }
}

/// `q * d + (random remainder below d)`, or `None` on overflow.
#[cfg(not(target_arch = "bpf"))]
fn compose(rng: &mut Rng, q: u128, d: u128) -> Option<u128> {
    q.checked_mul(d)?.checked_add(rng.u128() % d)
}

/// Operands for one fuzz iteration: picks a [`Path`] uniformly, then draws
/// `n, d` (`d != 0`) until they take it.
#[cfg(not(target_arch = "bpf"))]
pub fn operands(rng: &mut Rng) -> (u128, u128) {
    let path = Path::ALL[rng.below(Path::ALL.len() as u64) as usize];
    loop {
        let (n, d) = match path {
            Path::BothU64 => (bits(rng, 0, 64), bits(rng, 1, 64)),
            Path::DLt2p32 => (bits(rng, 65, 128), bits(rng, 1, 32)),
            Path::DU64 => (bits(rng, 65, 128), bits(rng, 33, 64)),
            Path::NLtD => {
                let d = bits(rng, 65, 128);
                (rng.u128() % d, d)
            }
            Path::QOne => {
                let d = bits(rng, 65, 128);
                (d.saturating_add(rng.u128() % d), d)
            }
            // q = 2 with a remainder under 2^64 keeps `n_hi - d_hi <= d_hi + 1`,
            // so the quotient-1 test runs, fails and falls through to Q33.
            Path::Q33 if rng.below(4) == 0 => {
                let d = bits(rng, 65, 127);
                let Some(n) = d
                    .checked_mul(2)
                    .and_then(|v| v.checked_add(bits(rng, 0, 64) % d))
                else {
                    continue;
                };
                (n, d)
            }
            Path::Q33 | Path::QU64 => {
                let q = match path {
                    Path::Q33 => bits(rng, 2, 33),
                    _ => bits(rng, 33, 64),
                };
                let d = bits(rng, 65, 129 - (128 - q.leading_zeros()));
                let Some(n) = compose(rng, q, d) else {
                    continue;
                };
                (n, d)
            }
        };
        if Path::of(n, d) == path {
            return (n, d);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::FUZZ_SEED;

    #[test]
    fn known_answers() {
        for &(name, n, d, q, r) in CASES {
            assert_eq!((n / d, n % d), (q, r), "{name}");
        }
    }

    #[test]
    fn named_scenarios_take_their_path() {
        let expect = [
            ("both_u64", Path::BothU64),
            ("d_lt_2p32", Path::DLt2p32),
            ("d_u64", Path::DU64),
            ("n_lt_d", Path::NLtD),
            ("q_one_close", Path::QOne),
            ("q_le_33_bits", Path::Q33),
            ("q_33_bits_boundary", Path::Q33),
            ("q_u64_estimate", Path::QU64),
            ("q_u64_max", Path::QU64),
            ("q33_max_corrections", Path::Q33),
            ("divlu_q1_max_corrections", Path::DU64),
            ("divlu_q0_max_corrections", Path::DU64),
            ("divlu_max_corrections", Path::DU64),
            ("worst_cu_udiv", Path::QU64),
            ("worst_cu_umod", Path::QU64),
            ("proved_worst_udiv", Path::QU64),
            ("proved_worst_umod", Path::QU64),
        ];
        for (name, path) in expect {
            let &(_, n, d, _, _) = CASES.iter().find(|c| c.0 == name).unwrap();
            assert_eq!(Path::of(n, d), path, "{name}");
        }
        for path in Path::ALL {
            assert!(
                expect.iter().any(|e| e.1 == path),
                "{path:?} has no scenario"
            );
        }
    }

    /// Correction steps of the Q33 path's `while`: how far the estimate
    /// `nt / (dt + 1)` lands below the quotient. Mirrors `udivmod128`.
    fn q33_corrections(n: u128, d: u128) -> u32 {
        assert_eq!(Path::of(n, d), Path::Q33);
        let k = ((n >> 64) as u64).leading_zeros();
        let (nt, dt) = ((n << k >> 64) as u64, (d << k >> 64) as u64);
        let q = if dt == u64::MAX { 0 } else { nt / (dt + 1) };
        let (mut q, mut r) = (u128::from(q), n - u128::from(q) * d);
        let mut steps = 0;
        while r >= d {
            q += 1;
            r -= d;
            steps += 1;
        }
        assert_eq!((q, r), (n / d, n % d));
        steps
    }

    /// One `divlu_norm` correction loop: the estimate, its final value and the
    /// number of decrements.
    fn divlu_loop(un: u64, un_next: u64, v: u64) -> (u64, u32) {
        const B: u64 = 1 << 32;
        let (vn1, vn0) = (v >> 32, v & (B - 1));
        let mut q = un / vn1;
        let mut rhat = un - q * vn1;
        let mut steps = 0;
        while q >= B || q * vn0 > (rhat << 32) + un_next {
            q -= 1;
            rhat += vn1;
            steps += 1;
            if rhat >= B {
                break;
            }
        }
        (q, steps)
    }

    /// Correction steps of the `q1` and `q0` loops of `divlu_norm` on the
    /// `DU64` path. Mirrors `udivmod128` and `divlu_norm`.
    fn divlu_corrections(n: u128, d: u128) -> (u32, u32) {
        assert_eq!(Path::of(n, d), Path::DU64);
        let (n_hi, n_lo, d) = ((n >> 64) as u64, n as u64, d as u64);
        let s = d.leading_zeros();
        let v = d << s;
        let un32 = ((u128::from(n_hi % d) << 64 | u128::from(n_lo)) << s >> 64) as u64;
        let un10 = n_lo << s;
        let (q1, steps1) = divlu_loop(un32, un10 >> 32, v);
        let un21 = (un32 << 32)
            .wrapping_add(un10 >> 32)
            .wrapping_sub(q1.wrapping_mul(v));
        let (q0, steps0) = divlu_loop(un21, un10 & 0xFFFF_FFFF, v);
        assert_eq!(
            u128::from(q1 << 32 | q0),
            (n % (u128::from(d) << 64)) / u128::from(d)
        );
        (steps1, steps0)
    }

    /// The `*_max_corrections` scenarios run their loop the maximum number of
    /// times: 4 for the Q33 estimate (`nt / (dt + 1)` with `dt >= 2^31` is
    /// below the quotient by less than `(2^33 + 1) / (2^31 + 1) + 1 < 5`), and
    /// 2 for each `divlu_norm` loop (Knuth's D: the digit estimate is at most 2
    /// high, and the 3-digit test is exact for a 2-digit divisor). A random
    /// sweep checks that nothing exceeds those bounds.
    #[test]
    fn corrections() {
        let case = |name| {
            let &(_, n, d, _, _) = CASES.iter().find(|c| c.0 == name).unwrap();
            (n, d)
        };
        let (n, d) = case("q33_max_corrections");
        assert_eq!(q33_corrections(n, d), 4);
        let (n, d) = case("divlu_q1_max_corrections");
        assert_eq!(divlu_corrections(n, d), (2, 0));
        let (n, d) = case("divlu_q0_max_corrections");
        assert_eq!(divlu_corrections(n, d), (0, 2));
        let (n, d) = case("divlu_max_corrections");
        assert_eq!(n, (d << 64) - 1);
        assert_eq!(divlu_corrections(n, d), (2, 2));

        let mut rng = Rng::new(FUZZ_SEED);
        for _ in 0..100_000 {
            let (n, d) = operands(&mut rng);
            match Path::of(n, d) {
                Path::Q33 => assert!(q33_corrections(n, d) <= 4, "{n:#x} / {d:#x}"),
                Path::DU64 => {
                    let (a, b) = divlu_corrections(n, d);
                    assert!(a <= 2 && b <= 2, "{n:#x} / {d:#x}");
                }
                _ => {}
            }
        }
    }

    /// The default 256 fuzz iterations hit every path; prints the counts.
    #[test]
    fn fuzz_covers_every_path() {
        let mut rng = Rng::new(FUZZ_SEED);
        let mut counts = [0usize; Path::ALL.len()];
        // Close high halves (the quotient-1 test is attempted) but q >= 2.
        let mut close_fallthrough = 0;
        for _ in 0..256 {
            let (n, d) = operands(&mut rng);
            assert_ne!(d, 0);
            let path = Path::of(n, d);
            counts[Path::ALL.iter().position(|&p| p == path).unwrap()] += 1;
            let (n_hi, d_hi) = ((n >> 64) as u64, (d >> 64) as u64);
            if d_hi != 0 && d <= n && n_hi - d_hi <= d_hi.wrapping_add(1) && n / d >= 2 {
                close_fallthrough += 1;
            }
        }
        for (path, count) in Path::ALL.iter().zip(counts) {
            println!("{path:?}: {count}");
            assert!(count > 0, "fuzz never takes {path:?}");
        }
        println!("close test attempted, q >= 2: {close_fallthrough}");
        assert!(
            close_fallthrough > 0,
            "fuzz never fails the quotient-1 test"
        );
    }
}
