//! `__umodti3`: u128 % u128 (remainder).
//!
//! Payload: `[n: u128][d: u128][expected: u128]`, two slots each.
//!
//! Scenarios (same names) and fuzz inputs are those of `udivti3`, with the
//! remainder as the expected value; see there for why `d` is never zero.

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
    measure(mode, r, (n, d), |(n, d)| n.checked_rem(d), Some(expected))
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::udivti3::{data, operands, CASES},
    crate::host::{rng::Rng, Scenario},
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    CASES
        .iter()
        .map(|&(name, n, d, _, r)| Scenario {
            name,
            data: data("umodti3", n, d, r),
        })
        .collect()
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (n, d) = operands(rng);
    data("umodti3", n, d, n % d)
}
