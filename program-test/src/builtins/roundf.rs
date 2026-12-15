//! `roundf`: f32 round to nearest, ties away from zero.
//!
//! See [`super::round_intf`] for the payload, the NaN contract and the
//! shared scenarios; `worst_cu` takes the longest path.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn roundf(a: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::round_intf::run(mode, r, roundf)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{rng::Rng, Scenario};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    super::round_intf::scenarios("roundf", f32::round, &[("worst_cu", 1.5)])
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    super::round_intf::fuzz("roundf", f32::round, rng)
}
