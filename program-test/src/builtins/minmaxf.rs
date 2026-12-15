//! Shared pieces of the f32 minimum/maximum builtin modules
//! (`fminimum_numf`, `fmaximum_numf`, `fminimumf`, `fmaximumf`); not a
//! builtin itself. See [`crate::host::minmaxf`] for the payload and the
//! references.
//!
//! `run` calls the libm symbol directly through a black-boxed function
//! pointer that takes the argument registers and returns `r0` as `u64`, so
//! the high halves reach the builtin as the payload has them, the whole
//! result register is checked, and LTO cannot inline the call.

#[cfg(target_arch = "bpf")]
use {super::measure, crate::wire::Reader};

/// The result register: compared exactly, or (`MODE_NAN`) a quiet f32 NaN in
/// the low half with a zero high half.
#[cfg(target_arch = "bpf")]
#[derive(PartialEq)]
struct Reg32(u64);

#[cfg(target_arch = "bpf")]
impl super::Checked for Reg32 {
    fn is_nan(&self) -> bool {
        self.0 >> 32 == 0 && self.0 & 0x7FFF_FFFF >= 0x7FC0_0000
    }
}

/// Runs the builtin `op` on the payload `[a][b][expected]`.
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub fn run(mode: u8, r: &mut Reader, op: unsafe extern "C" fn(u64, u64) -> u64) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.u64(), r.u64(), r.u64()) else {
        return false;
    };
    let op: unsafe extern "C" fn(u64, u64) -> u64 = core::hint::black_box(op);
    measure(
        mode,
        r,
        (a, b),
        move |(a, b)| Reg32(unsafe { op(a, b) }),
        Reg32(expected),
    )
}
