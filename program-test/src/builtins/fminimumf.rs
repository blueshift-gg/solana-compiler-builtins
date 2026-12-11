//! `fminimumf`: f32 IEEE 754-2019 `minimum` (the lesser operand, NaN if either is NaN; `-0 < +0`).
//!
//! See [`super::minmaxf`] and [`crate::host::minmaxf`] for the payload,
//! the reference ([`minimum`]) and the NaN contract.

#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

#[cfg(target_arch = "bpf")]
extern "C" {
    fn fminimumf(a: u64, b: u64) -> u64;
}

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    super::minmaxf::run(mode, r, fminimumf)
}

#[cfg(not(target_arch = "bpf"))]
use crate::host::{
    minmaxf::{self, minimum, rows, Op},
    rng::Rng,
    Scenario,
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    minmaxf::scenarios("fminimumf", minimum, &rows(Op::Minimum))
}

/// `a, b` from [`minmaxf::fuzz`]; the expected result is [`minimum`].
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    minmaxf::fuzz("fminimumf", minimum, rng)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host::minmaxf::check;

    #[test]
    fn known_answers() {
        check::known_answers(minimum, &rows(Op::Minimum));
    }
}
