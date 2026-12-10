//! `__unorddf2`: whether either f64 operand is NaN (the libcall of
//! `is_nan`, `clamp`, float-to-signed-int `as`).
//!
//! Payload: `[a: f64][b: f64][expected: i64]`, one slot each; `expected` is
//! the exact result as compiler-builtins defines it ([`unord_result`]: `1` if
//! either operand is NaN, else `0`), compared exactly. `run` calls the
//! `__unorddf2` symbol directly through a black-boxed function pointer, so
//! the Rust operator's own instructions stay out of the timed window and LTO
//! cannot inline the call.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __unorddf2(a: f64, b: f64) -> i64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.f64(), r.f64(), r.u64()) else {
        return false;
    };
    let cmp: unsafe extern "C" fn(f64, f64) -> i64 = core::hint::black_box(__unorddf2);
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| unsafe { cmp(a, b) } as u64,
        expected,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f64class::{cmp_exact_fuzz, cmp_exact_scenarios, unord_result, CmpExactRow, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    cmp_exact_scenarios("unorddf2", unord_result, &rows())
}

/// `a, b` from the `f64class` draw (`b = a` one time in eight); the expected
/// result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    cmp_exact_fuzz("unorddf2", unord_result, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<CmpExactRow> {
    let (inf, ninf) = (f64::INFINITY, f64::NEG_INFINITY);
    let max_nan = f64::from_bits(0x7FFF_FFFF_FFFF_FFFF);
    vec![
        ("ordered", 1.0, 2.0, 0),
        ("zeros", 0.0, -0.0, 0),
        ("inf", inf, ninf, 0),
        ("max", f64::MAX, f64::MAX, 0),
        ("nan", QNAN, 1.0, 1),
        ("nan_right", 1.0, QNAN, 1),
        ("nan_both", QNAN, QNAN, 1),
        ("snan", SNAN, inf, 1),
        ("neg_nan", -QNAN, 0.0, 1),
        ("max_nan", 0.0, -max_nan, 1),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f64class::check;

    #[test]
    fn known_answers() {
        check::cmp_exact_known_answers(unord_result, &rows());
    }
}
