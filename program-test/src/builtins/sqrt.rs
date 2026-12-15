//! `sqrt`: f64 square root, correctly rounded.
//!
//! Payload: `[a: f64][expected: f64]`, one slot each, compared bit-exactly
//! (`MODE_EXACT`). The expected result is [`reference`]: the host's
//! `f64::sqrt`, except where it is a NaN: a NaN input comes back quieted
//! (its payload kept), any other negative input gives `f64::NAN`. `run`
//! calls the `sqrt` symbol directly through a black-boxed function pointer,
//! so the timed window holds exactly one `callx` into the builtin.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_unary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn sqrt(a: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let op: unsafe extern "C" fn(f64) -> f64 = core::hint::black_box(sqrt);
    measure_f64_unary(mode, r, move |a| unsafe { op(a) })
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        f64class::{data, draw, f, MAX_SUB, MIN_SUB, QNAN, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// The builtin's result: the host's square root (correctly rounded on every
/// IEEE host), a NaN input quieted, `f64::NAN` for any other negative input.
#[cfg(not(target_arch = "bpf"))]
pub fn reference(a: f64) -> f64 {
    if a.is_nan() {
        f(a.to_bits() | 1 << 51)
    } else if a < 0.0 {
        f64::NAN
    } else {
        a.sqrt()
    }
}

/// `(scenario name, a)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, f64)> {
    vec![
        ("pos_zero", 0.0),
        ("neg_zero", -0.0),
        ("one", 1.0),
        ("two", 2.0),
        ("four", 4.0),
        ("quarter", 0.25),
        ("normal", std::f64::consts::PI),
        ("exact_square", 152415787532388367504942236884722755800955129.0),
        ("below_four", f(0x400F_FFFF_FFFF_FFFF)),
        ("below_one", f(0x3FEF_FFFF_FFFF_FFFF)),
        ("max", f64::MAX),
        ("min_normal", f64::MIN_POSITIVE),
        ("min_sub", MIN_SUB),
        ("max_sub", MAX_SUB),
        ("sub_mid", f(0x0000_0000_1234_5678)),
        ("inf", f64::INFINITY),
        ("neg_inf", f64::NEG_INFINITY),
        ("neg_one", -1.0),
        ("neg_sub", -MIN_SUB),
        ("nan", QNAN),
        ("snan", SNAN),
        ("neg_nan", f(0xFFF8_0000_0000_0001)),
        ("neg_snan", f(0xFFF0_0000_0000_0001)),
        // The costliest input: a subnormal of 7 significant bits (four steps
        // of the normalization, the first among them) whose root does not
        // round up (78 CUs in the builtin, proved tight).
        ("worst_cu", f(0x0000_0000_0000_0040)),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a)| Scenario {
            name,
            data: data("sqrt", MODE_EXACT, &[a], reference(a)),
        })
        .collect()
}

/// `a` from the `f64class` draw half of the time; otherwise a positive value
/// near a rounding decision: the square of a random 53-bit significand plus
/// or minus a few, or of a midpoint `(2m + 1) / 2`, scaled to a random binade
/// (subnormal ones included).
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = if rng.bool() {
        draw(rng)
    } else {
        let m = (1u128 << 52) | (rng.next_u64() & ((1 << 52) - 1)) as u128;
        // `m²` or `(m + ½)² = m² + m + ¼`, both 106 bits or 107: the top 53
        // bits as the significand, nudged.
        let sq = if rng.bool() { m * m } else { m * m + m };
        let top = (sq >> (sq.ilog2() - 52)) as u64;
        let top = top.wrapping_add([0, 1, u64::MAX][rng.below(3) as usize]) & ((1 << 52) - 1);
        let e = rng.below(2047);
        f(e << 52 | top)
    };
    data("sqrt", MODE_EXACT, &[a], reference(a))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        assert_eq!(reference(4.0).to_bits(), 0x4000_0000_0000_0000);
        assert_eq!(reference(-0.0).to_bits(), 0x8000_0000_0000_0000);
        assert_eq!(reference(-1.0).to_bits(), 0x7FF8_0000_0000_0000);
        assert_eq!(reference(SNAN).to_bits(), 0x7FF8_0000_0000_0001);
        assert_eq!(reference(MIN_SUB).to_bits(), 0x1E60_0000_0000_0000);
        assert_eq!(reference(2.0).to_bits(), 0x3FF6_A09E_667F_3BCD);
    }
}
