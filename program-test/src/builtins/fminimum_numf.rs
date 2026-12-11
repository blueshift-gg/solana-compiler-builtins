//! `fminimum_numf`: f32 IEEE 754-2019 `minimumNumber` (the lesser operand, a NaN operand ignored unless both are NaN; `-0 < +0`).
//!
//! See [`super::minmaxf`] and [`crate::host::minmaxf`] for the payload,
//! the reference ([`minimum_num`]) and the NaN contract.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fminimum_numf(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::minmaxf::run(mode, r, fminimum_numf)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    minmaxf::{self, minimum_num, rows, Op},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    minmaxf::scenarios("fminimum_numf", minimum_num, &rows(Op::MinimumNum))
}

/// `a, b` from [`minmaxf::fuzz`]; the expected result is [`minimum_num`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    minmaxf::fuzz("fminimum_numf", minimum_num, rng)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::minmaxf::check;

    #[test]
    fn known_answers() {
        check::known_answers(minimum_num, &rows(Op::MinimumNum));
    }
}
