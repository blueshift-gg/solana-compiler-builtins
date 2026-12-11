//! `__unordsf2`: whether either f32 operand is NaN (the libcall of
//! `is_nan`, `clamp`, float-to-signed-int `as`).
//!
//! Payload: `[a][b][expected: i64]`, one slot each; `a` and `b` are the
//! argument registers (the f32 bits in the low half, see
//! [`crate::host::f32class`]), `expected` the exact result as
//! compiler-builtins defines it ([`unord_result`]: `1` if either operand is
//! NaN, else `0`), compared exactly. `run` calls the `__unordsf2` symbol
//! directly through a black-boxed function pointer that takes the registers
//! as `u64`, so the high halves reach the builtin as the payload has them.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __unordsf2(a: u64, b: u64) -> i64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u64(), r.u64(), r.u64()) else {
        return false;
    };
    let cmp: unsafe extern "C" fn(u64, u64) -> i64 = core::hint::black_box(__unordsf2);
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
    f32class::{clean, cmp_fuzz, cmp_scenarios, f, reg, unord_result, CmpRow, QNAN, SNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    cmp_scenarios("unordsf2", unord_result, &rows())
}

/// `a, b` from the `f32class` draw (`b = a` one time in eight), random high
/// halves one time in two; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    cmp_fuzz("unordsf2", unord_result, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<CmpRow<i64>> {
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    let max_nan = f(0x7FFF_FFFF);
    let c = clean;
    vec![
        ("ordered", c(1.0, 2.0).0, c(1.0, 2.0).1, 0),
        ("zeros", c(0.0, -0.0).0, c(0.0, -0.0).1, 0),
        ("inf", c(inf, ninf).0, c(inf, ninf).1, 0),
        ("max", c(f32::MAX, f32::MAX).0, c(f32::MAX, f32::MAX).1, 0),
        ("nan", c(QNAN, 1.0).0, c(QNAN, 1.0).1, 1),
        ("nan_right", c(1.0, QNAN).0, c(1.0, QNAN).1, 1),
        ("nan_both", c(QNAN, QNAN).0, c(QNAN, QNAN).1, 1),
        ("snan", c(SNAN, inf).0, c(SNAN, inf).1, 1),
        ("neg_nan", c(-QNAN, 0.0).0, c(-QNAN, 0.0).1, 1),
        ("max_nan", c(0.0, -max_nan).0, c(0.0, -max_nan).1, 1),
        // The high halves are ignored: an f32 infinity with a set high half
        // is not a NaN, nor is it one with the high half a NaN's bits.
        ("dirty_hi", reg(inf, 0xFFFF_FFFF), reg(1.0, 0x7FF8_0000), 0),
        ("dirty_hi_nan", reg(1.0, 0xFFFF_FFFF), reg(QNAN, 0xDEAD_BEEF), 1),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f32class::check;

    #[test]
    fn known_answers() {
        check::cmp_known_answers(unord_result, &rows());
    }
}
