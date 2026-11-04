//! `__modti3`: signed 128-bit remainder; uses the same inputs as `divti3`.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

#[cfg(target_arch = "bpf")]
#[inline(never)]
pub fn run(mode: u8, r: &mut Reader) -> bool {
    let (Some(n), Some(d), Some(expected)) = (r.u128(), r.u128(), r.u128()) else {
        return false;
    };
    let builtin: unsafe fn(i128, i128) -> i128 =
        core::hint::black_box(solana_compiler_builtins::__modti3);
    measure(
        mode,
        r,
        (n as i128, d as i128),
        |(n, d)| unsafe { builtin(n, d) },
        expected as i128,
    )
}

#[cfg(not(target_arch = "bpf"))]
use {
    super::{
        divti3::{signed_operands, CASES},
        udivti3::data,
    },
    crate::host::{rng::Rng, Scenario},
};

#[cfg(not(target_arch = "bpf"))]
pub fn scenarios() -> Vec<Scenario> {
    CASES
        .iter()
        .map(|&(name, n, d)| {
            let expected = if d == 0 { n } else { n.wrapping_rem(d) };
            Scenario {
                name,
                data: data("modti3", n as u128, d as u128, expected as u128),
            }
        })
        .collect()
}

#[cfg(not(target_arch = "bpf"))]
pub fn fuzz(rng: &mut Rng) -> Vec<u8> {
    let (n, d) = signed_operands(rng);
    data("modti3", n as u128, d as u128, (n % d) as u128)
}
