//! `rint`: f64 round to nearest, ties to even (`round_ties_even`).
//!
//! See [`super::round_int`] for the payload, the NaN contract and the
//! shared scenarios; `worst_cu` takes the longest path.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn rint(a: f64) -> f64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::round_int::run(mode, r, rint)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{rng::Rng, Scenario};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    super::round_int::scenarios("rint", f64::round_ties_even, &[("worst_cu", 0.25)])
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    super::round_int::fuzz("rint", f64::round_ties_even, rng)
}
