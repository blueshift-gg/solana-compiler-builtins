//! `__eqsf2`: f32 comparison, the libcall of `==`.
//!
//! Payload: `[a][b][expected: i64]`, one slot each; `a` and `b` are the
//! argument registers (the f32 bits in the low half, see
//! [`crate::host::f32class`]), `expected` the exact result as
//! compiler-builtins defines it ([`le_result`]: `-1`, `0`, `1` for `<`,
//! `==`, `>`, and `1` if either operand is NaN), compared exactly, so the
//! scenarios pin the value and not only the predicate (`r == 0` exactly when
//! `a == b`). `__lesf2`, `__ltsf2`, `__eqsf2` and `__nesf2` share one body
//! and one scenario table ([`le_rows`]). `run` calls the `__eqsf2` symbol
//! directly through a black-boxed function pointer that takes the registers
//! as `u64`, so the high halves reach the builtin as the payload has them.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
extern "C" {
    fn __eqsf2(a: u64, b: u64) -> i64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u64(), r.u64(), r.u64()) else {
        return false;
    };
    let cmp: unsafe extern "C" fn(u64, u64) -> i64 = core::hint::black_box(__eqsf2);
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
    f32class::{cmp_fuzz, cmp_scenarios, le_result, le_rows},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    cmp_scenarios("eqsf2", le_result, &le_rows())
}

/// `a, b` from the `f32class` draw (`b = a` one time in eight), random high
/// halves one time in two; the expected result is the host's.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    cmp_fuzz("eqsf2", le_result, rng)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::f32class::{check, low};

    #[test]
    fn known_answers() {
        check::cmp_known_answers(le_result, &le_rows());
    }

    /// The exact result answers the caller's predicate: `r == 0` iff `a == b`.
    #[test]
    fn predicate() {
        for (name, a, b, _) in le_rows() {
            let (a, b) = (low(a), low(b));
            let r = le_result(a, b);
            assert_eq!(r == 0, a == b, "{name}");
        }
    }
}
