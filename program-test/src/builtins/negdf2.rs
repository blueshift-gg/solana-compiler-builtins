//! `__negdf2`: f64 negation.
//!
//! Payload: `[a: f64][expected: f64]`, one slot each. Negation is a pure sign
//! flip, so every result (NaNs included, payload and all) must match the
//! host's `-a` bit-exactly: this module never uses `MODE_NAN`.
//!
//! `run` calls the `__negdf2` symbol directly (an `extern "C"` declaration),
//! not the Rust `-` operator: on the pinned toolchain `-a` lowers to an inline
//! sign-bit XOR, which would never run the library function. The call goes
//! through a black-boxed function pointer because LTO inlines a direct call
//! to the (trivial) library function back into that same XOR.
//!
//! `vec_NN` are the vectors of the former `test_negdf2`, numbered by their
//! position there; a vector that coincides with a named scenario carries its
//! name instead.

#[cfg(target_arch = "bpf")]
use {super::measure_f64_unary, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __negdf2(a: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    // Through a black-boxed function pointer: a direct call is inlined by
    // LTO and turns back into the XOR.
    let negdf2: unsafe extern "C" fn(f64) -> f64 = core::hint::black_box(__negdf2);
    measure_f64_unary(mode, r, move |a| unsafe { negdf2(a) })
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{
        f64class::{data, draw, f, MIN_SUB, SNAN},
        rng::Rng,
        Scenario,
    },
    wire::MODE_EXACT,
};

/// `(scenario name, a, known result bits)`.
#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<(&'static str, f64, u64)> {
    vec![
        ("vec_01", 3.5, 0xC00C_0000_0000_0000),
        ("zero_operand", -0.0, 0),
        ("vec_03", 0.0, 0x8000_0000_0000_0000),
        ("inf_operand", f64::INFINITY, 0xFFF0_0000_0000_0000),
        ("vec_05", f64::NEG_INFINITY, 0x7FF0_0000_0000_0000),
        ("vec_06", f64::MIN_POSITIVE, 0x8010_0000_0000_0000),
        ("subnormal_operand", MIN_SUB, 0x8000_0000_0000_0001),
        ("nan_operand", f(0x7FF8_0000_0000_0001), 0xFFF8_0000_0000_0001),
        ("normal", std::f64::consts::PI, 0xC009_21FB_5444_2D18),
        ("snan_operand", SNAN, 0xFFF0_0000_0000_0001),
    ]
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    rows()
        .into_iter()
        .map(|(name, a, _)| Scenario {
            name,
            data: data("negdf2", MODE_EXACT, &[a], -a),
        })
        .collect()
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = draw(rng);
    data("negdf2", MODE_EXACT, &[a], -a)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn known_answers() {
        let rows = rows();
        for &(name, a, known) in &rows {
            assert_eq!((-a).to_bits(), known, "{name}");
        }
        let mut names: Vec<_> = rows.iter().map(|r| r.0).collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), rows.len(), "duplicate scenario names");
    }

    #[test]
    fn scenario_names() {
        let mut have: Vec<_> = rows()
            .iter()
            .map(|r| r.0)
            .filter(|n| !n.starts_with("vec_"))
            .collect();
        have.sort();
        let mut want = [
            "normal",
            "subnormal_operand",
            "nan_operand",
            "snan_operand",
            "inf_operand",
            "zero_operand",
        ];
        want.sort();
        assert_eq!(have, want);
    }
}
