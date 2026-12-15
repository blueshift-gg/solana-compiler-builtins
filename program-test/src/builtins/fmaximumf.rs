//! `fmaximumf`: f32 IEEE 754-2019 `maximum` (the greater operand, NaN if either is NaN; `-0 < +0`).
//!
//! See [`super::minmaxf`] and [`crate::host::minmaxf`] for the payload,
//! the reference ([`maximum`]) and the NaN contract.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fmaximumf(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::minmaxf::run(mode, r, fmaximumf)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    minmaxf::{self, maximum, rows, Op},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    minmaxf::scenarios("fmaximumf", maximum, &rows(Op::Maximum))
}

/// `a, b` from [`minmaxf::fuzz`]; the expected result is [`maximum`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    minmaxf::fuzz("fmaximumf", maximum, rng)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::minmaxf::check;

    #[test]
    fn known_answers() {
        check::known_answers(maximum, &rows(Op::Maximum));
    }
}
