//! Host-side harness: scenario and fuzz-input generation (not built for bpf).

pub mod addsf;
pub mod baseline;
pub mod f32class;
pub mod f64class;
pub mod minmax;
pub mod minmaxf;
pub mod rng;

use crate::wire::{self, MODE_SKIP};
use rng::Rng;

/// Fixed seed of the differential fuzzer (`tests/fuzz.rs`).
pub const FUZZ_SEED: u64 = 0x5EED_CAFE_F00D_D00D;

/// One CU-measured, correctness-checked invocation: full instruction data.
pub struct Scenario {
    pub name: &'static str,
    pub data: Vec<u8>,
}

/// A registered builtin as seen by the host tests.
pub struct Builtin {
    pub name: &'static str,
    pub scenarios: fn() -> Vec<Scenario>,
    pub fuzz: fn(&mut Rng) -> Vec<u8>,
}

/// Instruction data `[id(name): u64][mode: u8][7 zero bytes][payload]`; the
/// payload must already follow the slot rules in [`crate::wire`].
pub fn encode(name: &str, mode: u8, payload: &[u8]) -> Vec<u8> {
    let mut data = Vec::with_capacity(wire::HEADER_LEN + payload.len());
    data.extend_from_slice(&wire::id(name).to_le_bytes());
    data.push(mode);
    data.resize(wire::HEADER_LEN, 0);
    data.extend_from_slice(payload);
    data
}

/// One draw in eight is a fixed edge (`0` or `u64::MAX`), four are raw random
/// bits, and three are a power of two plus 0, 1 or -1 (the rounding and
/// saturation edges of the u64 conversions).
pub fn draw_u64(rng: &mut Rng) -> u64 {
    match rng.below(8) {
        0 => [0, u64::MAX][rng.below(2) as usize],
        1..=4 => rng.next_u64(),
        _ => {
            let p = 1u64 << rng.below(64);
            match rng.below(3) {
                0 => p,
                1 => p.wrapping_add(1),
                _ => p.wrapping_sub(1),
            }
        }
    }
}

/// The dispatch-overhead baseline: a noop routed like any builtin.
pub const HARNESS: Builtin = Builtin {
    name: "_harness",
    scenarios: harness_scenarios,
    fuzz: harness_fuzz,
};

fn harness_scenarios() -> Vec<Scenario> {
    vec![Scenario {
        name: "noop",
        data: encode("_harness", MODE_SKIP, &[]),
    }]
}

fn harness_fuzz(_: &mut Rng) -> Vec<u8> {
    encode("_harness", MODE_SKIP, &[])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn draw_u64_hits_both_edges() {
        let mut rng = Rng::new(FUZZ_SEED);
        let draws: Vec<u64> = (0..256).map(|_| draw_u64(&mut rng)).collect();
        assert!(draws.contains(&0));
        assert!(draws.contains(&u64::MAX));
    }
}
