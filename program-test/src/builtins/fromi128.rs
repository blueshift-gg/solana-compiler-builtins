//! Host-side helpers shared by the `u128`/`i128` to float conversions
//! (`floatuntidf`, `floattidf`, `floatuntisf`, `floattisf`): the payload and
//! the fuzz draws.

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{draw_u64, encode, rng::Rng},
    wire::MODE_EXACT,
};

/// Instruction data `[a: u128][expected: u64]` (three slots).
#[cfg(not(target_arch = "bpf"))]
pub fn data(name: &str, a: u128, expected: u64) -> Vec<u8> {
    let mut payload = a.to_le_bytes().to_vec();
    payload.extend_from_slice(&expected.to_le_bytes());
    encode(name, MODE_EXACT, &payload)
}

/// A `u128` for the conversions to a float of `p` significant bits (24 or
/// 53): one draw in four is two `draw_u64` halves (edges, random bits, powers
/// of two ±1, so either half may be 0); the rest put the leading bit at a
/// random place, `p - 1` random bits below it, and below those a midpoint,
/// one off it, zero, random bits, a single bit, or a single bit in the low
/// half only (the sticky bit the window must keep).
#[cfg(not(target_arch = "bpf"))]
pub fn draw_round_u128(rng: &mut Rng, p: u32) -> u128 {
    if rng.below(4) == 0 {
        return (draw_u64(rng) as u128) << 64 | draw_u64(rng) as u128;
    }
    let lead = rng.below(128) as u32;
    if lead < p {
        // Exact: any integer below `2^(lead + 1)`.
        let r = (rng.next_u64() as u128) << 64 | rng.next_u64() as u128;
        return r & ((2u128 << lead) - 1);
    }
    let drop = lead - (p - 1);
    let sig = (1u128 << (p - 1)) | ((rng.next_u64() as u128) & ((1 << (p - 1)) - 1));
    let half = 1u128 << (drop - 1);
    let low = match rng.below(7) {
        0 => half,
        1 => half + 1,
        2 => half - 1,
        3 => 0,
        4 => ((rng.next_u64() as u128) << 64 | rng.next_u64() as u128) & ((half << 1) - 1),
        5 => 1 << rng.below(u64::from(drop)),
        // A tie broken only by a bit far below (in the low half, if any).
        _ => half | 1 << rng.below(u64::from(drop.min(64))),
    };
    sig << drop | low
}
