//! `__multi3`: i128 × i128 (wrapping).
//!
//! Payload: `[a: i128][b: i128][expected: i128]`, two slots each.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u128(), r.u128(), r.u128()) else {
        return false;
    };
    measure(
        mode,
        r,
        (a as i128, b as i128),
        |(a, b)| a.wrapping_mul(b),
        expected as i128,
    )
}

#[cfg(not(target_arch = "bpf"))]
use crate::{
    host::{encode, rng::Rng, Scenario},
    wire::MODE_EXACT,
};

#[cfg(not(target_arch = "bpf"))]
fn data(a: i128, b: i128) -> Vec<u8> {
    let mut payload = Vec::with_capacity(48);
    for v in [a, b, a.wrapping_mul(b)] {
        payload.extend_from_slice(&v.to_le_bytes());
    }
    encode("multi3", MODE_EXACT, &payload)
}

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    [
        ("small", 0x1111_2222_3333_4444, 3),
        ("wide", 1 << 100, 3),
        ("negative", -(1 << 100), 3),
        ("overflow", i128::MAX, 2),
    ]
    .into_iter()
    .map(|(name, a, b)| Scenario {
        name,
        data: data(a, b),
    })
    .collect()
}

/// Operands of random width (0..=128 significant bits) and sign, so small,
/// mixed and overflowing products are all common.
#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let a = operand(rng);
    let b = operand(rng);
    data(a, b)
}

#[cfg(not(target_arch = "bpf"))]
fn operand(rng: &mut Rng) -> i128 {
    let v = rng.u128().checked_shr(rng.below(129) as u32).unwrap_or(0) as i128;
    if rng.bool() {
        v.wrapping_neg()
    } else {
        v
    }
}
