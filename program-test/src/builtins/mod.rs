//! One module per builtin. Each exposes, on bpf,
//! `#[inline(never)] pub fn run(mode: u8, r: &mut Reader) -> bool`, and on the
//! host `pub fn scenarios() -> Vec<Scenario>` and
//! `pub fn fuzz(rng: &mut Rng) -> Vec<u8>`.
//!
//! `run` decodes its inputs and hands them, with the builtin call as a
//! closure, to [`measure`] (or [`measure_with`] when the check needs more
//! than comparing the result, as for the memory builtins, whose shared pieces
//! live in [`mem`]). `dispatch` additionally requires the payload to be fully
//! consumed.
//!
//! # The timed window
//!
//! Every baseline is the cost of the instructions between two
//! `sol_remaining_compute_units` syscalls (`call` to murmur3 hash
//! `0xEDEF5AEE`, shown by `llvm-objdump` as `call -0x1210a512`) minus
//! [`CALIBRATION`]. Tools that read the program's disassembly (`xtask extract`)
//! rely on this contract:
//!
//! - The builtin is the only `call` or `callx` between the two syscalls.
//!   Everything else in the window is glue around it: argument and result
//!   moves, spills and reloads, and in `udivti3`/`umodti3` the zero-divisor
//!   test that `/` and `%` emit. `_harness` is the one window with no call.
//! - A `callx` target is an `lddw` constant (the symbol's address) that was
//!   stored to a stack slot through `black_box` before the first syscall. It
//!   reaches the `callx` register only through stack spills and reloads
//!   (`stxdw`/`ldxdw` on `r10`) and register moves, possibly reloaded before
//!   the window into a callee-saved register, or spilled again inside it
//!   with the other inputs.
//! - `fixed_*` windows of the memory builtins call the `#[inline(never)]`
//!   `fixed::<N>` wrapper (chosen by `n` before the window), not the
//!   builtin. The intrinsic is expanded inside the wrapper and may itself
//!   call the builtin for large `N`.
//!
//! `xtask extract` (xtask/src/extract.rs) checks all of this on a traced run
//! of every scenario and fails if any window deviates.
//!
//! The float operators (`a + b` and so on) lower to a direct `call` to the
//! libcall; the conversions and the memory builtins' `dyn`/`fwd`/`bwd`/`eq`/
//! `ne` scenarios use `callx` through a black-boxed function pointer.

pub mod adddf3;
pub mod addsf;
pub mod addsf3;
pub mod bcmp;
pub mod cbrt;
pub mod cbrtf;
pub mod ceil;
pub mod ceilf;
pub mod divdf3;
pub mod divsf3;
pub mod divti3;
pub mod eqdf2;
pub mod eqsf2;
pub mod extendsfdf2;
pub mod fdim;
pub mod fdimf;
pub mod fixdfdi;
pub mod fixdfti;
pub mod fixsfdi;
pub mod fixsfti;
pub mod fixunsdfdi;
pub mod fixunsdfti;
pub mod fixunssfdi;
pub mod fixunssfti;
pub mod floatdidf;
pub mod floatdisf;
pub mod floatsidf;
pub mod floatsisf;
pub mod floattidf;
pub mod floattisf;
pub mod floatundidf;
pub mod floatundisf;
pub mod floatunsidf;
pub mod floatunsisf;
pub mod floatuntidf;
pub mod floatuntisf;
pub mod floor;
pub mod floorf;
pub mod fma;
pub mod fmaf;
pub mod fmaximum;
pub mod fmaximum_num;
pub mod fmaximum_numf;
pub mod fmaximumf;
pub mod fminimum;
pub mod fminimum_num;
pub mod fminimum_numf;
pub mod fminimumf;
pub mod fmod;
pub mod fmodf;
pub mod fromi128;
pub mod gedf2;
pub mod gesf2;
pub mod gtdf2;
pub mod gtsf2;
pub mod ledf2;
pub mod lesf2;
pub mod ltdf2;
pub mod ltsf2;
pub mod mem;
pub mod memcmp;
pub mod memcpy;
pub mod memmove;
pub mod memset;
pub mod minmaxf;
pub mod modti3;
pub mod muldf3;
pub mod mulsf3;
pub mod multi3;
pub mod nedf2;
pub mod negdf2;
pub mod nesf2;
pub mod powidf2;
pub mod powisf2;
pub mod rint;
pub mod rintf;
pub mod round;
pub mod round_int;
pub mod round_intf;
pub mod roundf;
pub mod sqrt;
pub mod sqrtf;
pub mod subdf3;
pub mod subsf3;
pub mod trunc;
pub mod truncdfsf2;
pub mod truncf;
pub mod udivti3;
pub mod umodti3;
pub mod unorddf2;
pub mod unordsf2;

/// murmur3-32 of the syscall names (sBPF v3 static syscalls).
#[cfg(target_arch = "bpf")]
const SOL_REMAINING_COMPUTE_UNITS: usize = 0xEDEF5AEE;
#[cfg(target_arch = "bpf")]
const SOL_SET_RETURN_DATA: usize = 0xA226D3EB;

/// `before - after` of two back-to-back [`remaining`] reads: the syscall's
/// own cost plus the instructions around it. Asserted by `_harness`, whose
/// measured value must be 0.
///
/// 102 = the second read (its `call` plus the syscall's base cost) plus the
/// one `mov` that saves the first read's result: the empty window. It was
/// 103 while the `_harness` window also held a stray `r8 = 0` that LLVM
/// scheduled there, which made every other baseline read 1 CU low.
#[cfg(target_arch = "bpf")]
pub const CALIBRATION: u64 = 102;

#[cfg(target_arch = "bpf")]
#[inline(always)]
fn remaining() -> u64 {
    let syscall: unsafe extern "C" fn() -> u64 =
        unsafe { core::mem::transmute(SOL_REMAINING_COMPUTE_UNITS) };
    unsafe { syscall() }
}

#[cfg(target_arch = "bpf")]
#[inline(always)]
fn set_return_data(data: &[u8]) {
    let syscall: unsafe extern "C" fn(*const u8, u64) =
        unsafe { core::mem::transmute(SOL_SET_RETURN_DATA) };
    unsafe { syscall(data.as_ptr(), data.len() as u64) }
}

/// A builtin result that `measure` can check. `is_nan` backs `MODE_NAN`
/// ("any NaN matches"); only float results can be NaN.
#[cfg(target_arch = "bpf")]
pub trait Checked: PartialEq {
    fn is_nan(&self) -> bool {
        false
    }
}

#[cfg(target_arch = "bpf")]
impl Checked for () {}
#[cfg(target_arch = "bpf")]
impl Checked for i128 {}
#[cfg(target_arch = "bpf")]
impl Checked for u64 {}
#[cfg(target_arch = "bpf")]
impl Checked for Option<u128> {}

/// The bits of an `f64` result: compared bit-exactly (so `-0.0 != 0.0` and a
/// NaN equals itself), or by NaN-ness under `MODE_NAN`.
#[cfg(target_arch = "bpf")]
#[derive(PartialEq)]
pub struct Bits(pub u64);

#[cfg(target_arch = "bpf")]
impl Checked for Bits {
    fn is_nan(&self) -> bool {
        self.0 & !(1 << 63) > 0x7FF0_0000_0000_0000
    }
}

/// `measure` for `f64 op f64` builtins; payload `[a][b][expected]`, one slot each.
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub fn measure_f64_binary(
    mode: u8,
    r: &mut crate::wire::Reader,
    op: impl FnOnce((f64, f64)) -> f64,
) -> bool {
    let (Some(a), Some(b), Some(expected)) = (r.f64(), r.f64(), r.f64()) else {
        return false;
    };
    measure(
        mode,
        r,
        (a, b),
        |i| Bits(op(i).to_bits()),
        Bits(expected.to_bits()),
    )
}

/// `measure` for `op f64` builtins; payload `[a][expected]`, one slot each.
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub fn measure_f64_unary(
    mode: u8,
    r: &mut crate::wire::Reader,
    op: impl FnOnce(f64) -> f64,
) -> bool {
    let (Some(a), Some(expected)) = (r.f64(), r.f64()) else {
        return false;
    };
    measure(
        mode,
        r,
        a,
        |a| Bits(op(a).to_bits()),
        Bits(expected.to_bits()),
    )
}

/// Runs `f(inputs)` once between two compute-meter reads, checks the result
/// against `expected` according to `mode`, and on success returns the CUs
/// spent in between (minus [`CALIBRATION`]) as 8-byte LE return data.
///
/// `expected` goes through `black_box` before the first read, so it is
/// materialized outside the measured window; the rest is [`measure_with`].
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub fn measure<I, T: Checked>(
    mode: u8,
    r: &mut crate::wire::Reader,
    inputs: I,
    f: impl FnOnce(I) -> T,
    expected: T,
) -> bool {
    let expected = core::hint::black_box(expected);
    measure_with(r, inputs, f, |got| match mode {
        crate::wire::MODE_EXACT => got == expected,
        crate::wire::MODE_NAN => got.is_nan(),
        crate::wire::MODE_SKIP => true,
        _ => false,
    })
}

/// Runs `f(inputs)` once between two compute-meter reads, then `check(result)`
/// (after the second read, so it is not timed); on success returns the CUs
/// spent in between (minus [`CALIBRATION`]) as 8-byte LE return data.
///
/// `r` goes through `black_box` before the first read, so decoding and the
/// reader's length bookkeeping are finished outside the measured window;
/// `inputs` go through it after, so they can neither be folded into the call
/// nor let the call float above the first read; the result goes through
/// `black_box` before the second read, so the call is executed inside the
/// window even when `check` ignores it. Anything else the caller prepares
/// before the window (a scratch buffer, a function pointer) must be
/// black-boxed by the caller before calling this.
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub fn measure_with<I, T>(
    r: &mut crate::wire::Reader,
    inputs: I,
    f: impl FnOnce(I) -> T,
    check: impl FnOnce(T) -> bool,
) -> bool {
    // Finish decoding and the reader bookkeeping first: the barrier forces
    // `r`'s new state to be materialized before the first read, so none of
    // it can be scheduled into the timed window.
    core::hint::black_box(&mut *r);
    let before = remaining();
    // Must stay after the read: with opaque inputs already in hand LLVM would
    // hoist the (pure) call above the first read and time nothing.
    let inputs = core::hint::black_box(inputs);
    let got = core::hint::black_box(f(inputs));
    let after = remaining();
    let used = before.wrapping_sub(after).wrapping_sub(CALIBRATION);
    let ok = check(got);
    if ok {
        set_return_data(&used.to_le_bytes());
    }
    ok
}
