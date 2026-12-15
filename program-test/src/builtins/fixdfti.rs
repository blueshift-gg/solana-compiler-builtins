//! `__fixdfti`: f64 to i128 (`x as i128`), truncating toward zero.
//!
//! Payload: `[a: f64][expected: i128]`, one slot for `a`, two for the result
//! (low half first). The expected result is the host's `a as i128` with Rust's
//! saturating semantics (NaN gives 0, magnitudes from `2^127` give `i128::MAX` or `i128::MIN`), compared exactly. Rust's `as` guards the
//! call with `__gedf2`/`__gtdf2`/`__unorddf2` and discards an out-of-range result, but a direct caller
//! of the symbol (`to_int_unchecked`, or this harness) may rely on the
//! saturation.
//!
//! `run` calls the symbol through a black-boxed function pointer, so the
//! cast's own instructions stay out of the timed window. The builtin returns
//! the result in `r0` (low half) and `r2` (high half), as `__udivti3` does.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __fixdfti(a: f64) -> i128;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.f64(), r.u128()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(f64) -> i128 = core::hint::black_box(__fixdfti);
    measure(
        mode,
        r,
        a,
        move |a| unsafe { conv(a) as i128 },
        expected as i128,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        encode,
        f64class::{draw, f, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// `(scenario name, a, known result)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, f64, i128)> {
    vec![
        ("zero", 0.0, 0),
        ("neg_zero", -0.0, 0),
        ("min_sub", -MIN_SUB, 0),
        ("below_one", f(0xBFEF_FFFF_FFFF_FFFF), 0),
        ("one", 1.0, 1),
        ("neg_one", -1.0, -1),
        ("frac", 2.75, 2),
        ("neg_frac", -2.75, -2),
        ("normal", -255.75, -255),
        // The top of the one-word path, where the magnitude needs all 64 bits.,
        ("max_below_2p64", f(0x43EF_FFFF_FFFF_FFFF), 0xFFFF_FFFF_FFFF_F800),
        ("neg_max_below_2p64", f(0xC3EF_FFFF_FFFF_FFFF), -0xFFFF_FFFF_FFFF_F800),
        // The two-word path: its bottom (the low half 0 after negation), a value,
        // with bits in both halves, its top.,
        ("exact_2p64", 18446744073709551616.0, 1 << 64),
        ("neg_exact_2p64", -18446744073709551616.0, -(1 << 64)),
        ("both_halves", f(0x4410_0000_0000_0001), (1 << 66) + (1 << 14)),
        ("neg_both_halves", f(0xC410_0000_0000_0001), -((1 << 66) + (1 << 14))),
        ("max_below_2p127", f(0x47DF_FFFF_FFFF_FFFF), 0x7FFF_FFFF_FFFF_FC00 << 64),
        ("neg_max_below_2p127", f(0xC7DF_FFFF_FFFF_FFFF), -(0x7FFF_FFFF_FFFF_FC00 << 64)),
        ("exact_neg_2p127", -170141183460469231731687303715884105728.0, i128::MIN),
        ("ge_2p127_saturate", 170141183460469231731687303715884105728.0, i128::MAX),
        ("max", f64::MAX, i128::MAX),
        ("min", f64::MIN, i128::MIN),
        ("inf", f64::INFINITY, i128::MAX),
        ("neg_inf", f64::NEG_INFINITY, i128::MIN),
        ("nan", QNAN, 0),
        ("snan", SNAN, 0),
        ("neg_nan", f(0xFFF8_0000_0000_0000), 0),
    ]
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: f64) -> Vec<u8> {
    let mut payload = a.to_bits().to_le_bytes().to_vec();
    payload.extend_from_slice(&(a as i128).to_le_bytes());
    encode("fixdfti", MODE_EXACT, &payload)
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

/// `a` from the `f64class` draw half of the time; otherwise a random
/// significand and sign with a biased exponent in `1020..=1155` (`|a|` from
/// `1/8` to `2^132`), which covers both conversion paths and saturation.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    if rng.bool() {
        return data(draw(rng));
    }
    let e = 1020 + rng.below(136);
    let bits = (rng.next_u64() & 0x800F_FFFF_FFFF_FFFF) | e << 52;
    data(f(bits))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!(a as i128, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
