use core::ffi::c_void;

use super::{copy::copy_forward, syscalls::sol_memcpy};

/// Not part of the stable API (`pub` only so `program-test` can read it); may change
/// in any release.
#[cfg(target_arch = "bpf")]
#[doc(hidden)]
pub const INLINE_MEMCPY_THRESHOLD: usize = 2;

#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let dst_u8 = dst.cast::<u8>();
    let src_u8 = src.cast::<u8>();

    // The ranges must not overlap, and `dst == src` counts as overlap: for
    // `n > INLINE_MEMCPY_THRESHOLD`, `sol_memcpy_` rejects it and the VM
    // aborts the program ("Overlapping copy"). (The inline path below happens
    // to work for `dst == src`.) Use `memmove` for overlapping buffers.
    if n > INLINE_MEMCPY_THRESHOLD {
        sol_memcpy(dst_u8, src_u8, n);
    } else {
        unsafe { copy_forward(dst_u8, src_u8, n) };
    }
    dst
}
