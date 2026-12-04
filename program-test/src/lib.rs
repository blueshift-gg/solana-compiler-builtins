#![cfg_attr(target_arch = "bpf", no_std)]
use solana_compiler_builtins as _;

pub mod builtins;
#[cfg(not(target_arch = "bpf"))]
pub mod host;
pub mod registry;
pub mod wire;

#[cfg(target_arch = "bpf")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    unsafe { core::hint::unreachable_unchecked() }
}

/// # Safety
/// `_input` is the SBF input region (see the layout below).
#[unsafe(no_mangle)]
pub unsafe fn entrypoint(_input: *mut u8) -> u64 {
    #[cfg(target_arch = "bpf")]
    {
        // Zero accounts: input = [num_accounts u64][data_len u64][data…]. The
        // input region is 8-aligned, so the length and the id are aligned
        // loads (unaligned ones lower to byte-by-byte loads on bpf).
        let len = unsafe { *(_input.add(8) as *const u64) } as usize;
        let data = unsafe { core::slice::from_raw_parts(_input.add(16), len) };

        // [id u64][mode u8][7 pad][payload…] (see wire.rs).
        if len < wire::HEADER_LEN {
            return 1;
        }
        let id = unsafe { *(_input.add(16) as *const u64) };
        // SAFETY: the payload starts at input+32, which is 8-aligned.
        let mut r = unsafe { wire::Reader::new_unchecked(&data[wire::HEADER_LEN..]) };
        if registry::dispatch(id, data[8], &mut r) != Some(true) {
            return 1;
        }
    }
    0
}
