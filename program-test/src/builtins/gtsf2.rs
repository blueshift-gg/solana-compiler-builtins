//! `__gtsf2`: f32 comparison, `a > b`.
//!
//! Payload: `[a][b][expected: u64]`, one slot each; `a` and `b` are the
//! argument registers (the f32 bits in the low half, see
//! [`crate::host::f32class`]), `expected` the host's `a > b` widened to 0
//! or 1. Only the libgcc contract is checked, not the exact return value:
//! the result is `> 0` exactly when `a > b`. The predicate is evaluated
//! outside the timed window (the [`Ret`] wrapper compares it in `PartialEq`).
//! `run` calls the `__gtsf2` symbol directly through a black-boxed function
//! pointer that takes the registers as `u64`, so the high halves reach the
//! builtin as the payload has them.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

/// The raw return value; equal when the predicate agrees.
#[cfg(target_arch = "bpf")]
struct Ret(i64);

#[cfg(target_arch = "bpf")]
impl PartialEq for Ret {
    fn eq(&self, other: &Self) -> bool {
        (self.0 > 0) == (other.0 > 0)
    }
}

#[cfg(target_arch = "bpf")]
impl super::Checked for Ret {}

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __gtsf2(a: u64, b: u64) -> i64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u64(), r.u64(), r.u8()) else {
        return false;
    };
    let cmp: unsafe extern "C" fn(u64, u64) -> i64 = core::hint::black_box(__gtsf2);
    // Any value on the right side of the predicate stands for the bool.
    let expected = Ret(if expected == 1 { 1 } else { 0 });
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| Ret(unsafe { cmp(a, b) }),
        expected,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    f32class::{clean, cmp_fuzz, cmp_scenarios, reg, CmpRow, MIN_SUB, QNAN},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
fn op(a: f32, b: f32) -> bool {
    a > b
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    cmp_scenarios("gtsf2", op, &rows())
}

/// `a, b` from the `f32class` draw (`b = a` one time in eight), random high
/// halves one time in two; the expected answer is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    cmp_fuzz("gtsf2", op, rng)
}

#[cfg(not(target_arch = "bpf"))]
#[rustfmt::skip]
fn rows() -> Vec<CmpRow<bool>> {
    let (inf, ninf) = (f32::INFINITY, f32::NEG_INFINITY);
    let c = clean;
    vec![
        ("gt", c(2.0, 1.0).0, c(2.0, 1.0).1, true),
        ("eq", c(1.0, 1.0).0, c(1.0, 1.0).1, false),
        ("lt", c(1.0, 2.0).0, c(1.0, 2.0).1, false),
        ("both_neg", c(-1.0, -2.0).0, c(-1.0, -2.0).1, true),
        ("both_neg_lt", c(-2.0, -1.0).0, c(-2.0, -1.0).1, false),
        ("both_neg_eq", c(-1.0, -1.0).0, c(-1.0, -1.0).1, false),
        ("signed_zeros", c(0.0, -0.0).0, c(0.0, -0.0).1, false),
        ("signed_zeros_rev", c(-0.0, 0.0).0, c(-0.0, 0.0).1, false),
        ("mixed_sign", c(1.0, -1.0).0, c(1.0, -1.0).1, true),
        ("mixed_sign_rev", c(-1.0, 1.0).0, c(-1.0, 1.0).1, false),
        ("inf", c(inf, f32::MAX).0, c(inf, f32::MAX).1, true),
        ("inf_ninf", c(inf, ninf).0, c(inf, ninf).1, true),
        ("inf_inf", c(inf, inf).0, c(inf, inf).1, false),
        ("ninf_ninf", c(ninf, ninf).0, c(ninf, ninf).1, false),
        ("min_positive", c(f32::MIN_POSITIVE, 0.0).0, c(f32::MIN_POSITIVE, 0.0).1, true),
        ("min_sub", c(MIN_SUB, 0.0).0, c(MIN_SUB, 0.0).1, true),
        ("nan", c(QNAN, 1.0).0, c(QNAN, 1.0).1, false),
        ("nan_right", c(1.0, QNAN).0, c(1.0, QNAN).1, false),
        ("nan_both", c(QNAN, QNAN).0, c(QNAN, QNAN).1, false),
        // The high halves are ignored.
        ("dirty_hi", reg(-1.0, 0xDEAD_BEEF), reg(-1.0, 0x1234_5678), false),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f32class::check;

    #[test]
    fn known_answers() {
        check::cmp_known_answers(op, &rows());
    }
}
