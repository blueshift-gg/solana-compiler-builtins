//! `__fixunsdfti`: f64 to u128 (`x as u128`), truncating toward zero.
//!
//! Payload: `[a: f64][expected: u128]`, one slot for `a`, two for the result
//! (low half first). The expected result is the host's `a as u128` with Rust's
//! saturating semantics (NaN and negative give 0, `2^128` and above give `u128::MAX`), compared exactly. Rust's `as` guards the
//! call with `__gedf2`/`__gtdf2` and discards an out-of-range result, but a direct caller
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
    fn __fixunsdfti(a: f64) -> u128;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(expected)) = (r.f64(), r.u128()) else {
        return false;
    };
    let conv: unsafe extern "C" fn(f64) -> u128 = core::hint::black_box(__fixunsdfti);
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
fn rows() -> Vec<(&'static str, f64, u128)> {
    vec![
        ("zero", 0.0, 0),
        ("neg_zero", -0.0, 0),
        ("min_sub", MIN_SUB, 0),
        ("below_one", f(0x3FEF_FFFF_FFFF_FFFF), 0),
        ("one", 1.0, 1),
        ("frac", 2.75, 2),
        ("normal", 255.75, 255),
        // The top of the one-word path.,
        ("max_below_2p64", f(0x43EF_FFFF_FFFF_FFFF), 0xFFFF_FFFF_FFFF_F800),
        // The two-word path: its bottom, a value with bits in both halves, its top.,
        ("exact_2p64", 18446744073709551616.0, 1 << 64),
        ("mid", f(0x4430_0000_0000_0001), (1 << 68) + (1 << 16)),
        ("both_halves", f(0x4410_0000_0000_0001), (1 << 66) + (1 << 14)),
        ("max_below_2p128", f(0x47EF_FFFF_FFFF_FFFF), 0xFFFF_FFFF_FFFF_F800 << 64),
        ("ge_2p128_saturate", f(0x47F0_0000_0000_0000), u128::MAX),
        ("max", f64::MAX, u128::MAX),
        ("inf", f64::INFINITY, u128::MAX),
        ("negative", -1.0, 0),
        ("neg_big", -1e30, 0),
        ("neg_inf", f64::NEG_INFINITY, 0),
        ("nan", QNAN, 0),
        ("snan", SNAN, 0),
        ("neg_nan", f(0xFFF8_0000_0000_0000), 0),
    ]
}

#[cfg(not(target_arch = "bpf"))]
fn data(a: f64) -> Vec<u8> {
    let mut payload = a.to_bits().to_le_bytes().to_vec();
    payload.extend_from_slice(&(a as u128).to_le_bytes());
    encode("fixunsdfti", MODE_EXACT, &payload)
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
            assert_eq!(a as u128, known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }
}
