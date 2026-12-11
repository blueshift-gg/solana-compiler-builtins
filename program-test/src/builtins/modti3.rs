//! `__modti3`: i128 % i128 (remainder of the truncating division, with the
//! dividend's sign).
//!
//! Payload: `[a: i128][b: i128][expected: i128]`, two slots each.
//!
//! Scenarios (same names) and fuzz inputs are those of `divti3`, with the
//! remainder as the expected value; see there for why `b == 0` and
//! `i128::MIN % -1` are never exercised (Rust's `%` checks both).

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
    // `%` without its zero and overflow tests: they are checked above, before the window,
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
            a % b
        },
        expected as i128,
    )
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::divti3::{data, operands, CASES},
    crate::host::{rng::Rng, Scenario},
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    CASES
        .iter()
        .map(|&(name, a, b)| Scenario {
            name,
            data: data("modti3", a, b, a % b),
        })
        .collect()
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (a, b) = operands(rng);
    data("modti3", a, b, a % b)
}
