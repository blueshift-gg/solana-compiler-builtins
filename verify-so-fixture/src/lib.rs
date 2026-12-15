//! A small program for `make verify-so-fixture`: a `u128` mul-div (`__multi3`,
//! `__udivti3`) and a copy of a run-time length (`memcpy`). Built with the
//! harness's flags and the listing linker (scripts/sbpf-linker-asm.sh), its
//! three libcalls are the proved bytes; with `weak-linkage` they are upstream
//! `compiler_builtins`' (CONTRIBUTING.md, "Overriding a builtin"), which
//! `verify-so --asm` must report.
#![no_std]
use solana_compiler_builtins as _;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { core::hint::unreachable_unchecked() }
}

/// # Safety
/// `input` is the SBF input region: [u64 count][u64 len][data...].
#[unsafe(no_mangle)]
pub unsafe fn entrypoint(input: *mut u8) -> u64 {
    let len = unsafe { *(input.add(8) as *const u64) } as usize;
    let data = unsafe { core::slice::from_raw_parts_mut(input.add(16), len) };
    if len < 64 {
        return 1;
    }
    let w = |k: usize| u64::from_le_bytes(data[8 * k..8 * k + 8].try_into().unwrap());
    let (x, y, dx) = (w(0) as u128, w(1) as u128, w(2) as u128);
    let dy = y * dx / (x + dx + 1);
    let k = (w(3) as usize) % 32;
    let (lo, hi) = data.split_at_mut(32);
    lo[..k].copy_from_slice(&hi[..k]);
    dy as u64
}
