//! `fmaximum_numf`: f32 IEEE 754-2019 `maximumNumber` (the greater operand, a NaN operand ignored unless both are NaN; `-0 < +0`).
//!
//! See [`super::minmaxf`] and [`crate::host::minmaxf`] for the payload,
//! the reference ([`maximum_num`]) and the NaN contract.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fmaximum_numf(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::minmaxf::run(mode, r, fmaximum_numf)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    minmaxf::{self, maximum_num, rows, Op},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    minmaxf::scenarios("fmaximum_numf", maximum_num, &rows(Op::MaximumNum))
}

/// `a, b` from [`minmaxf::fuzz`]; the expected result is [`maximum_num`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    minmaxf::fuzz("fmaximum_numf", maximum_num, rng)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::minmaxf::check;

    #[test]
    fn known_answers() {
        check::known_answers(maximum_num, &rows(Op::MaximumNum));
    }
}
