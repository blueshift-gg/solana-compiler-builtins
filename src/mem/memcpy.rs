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

    // LLVM's `llvm.memcpy` permits equal source and destination pointers.
    // Return `dst` directly for a self-copy because `sol_memcpy_` rejects
    // overlapping nonempty ranges. Use `memmove` for partial overlap.
    if dst_u8 as *const u8 == src_u8 {
        return dst;
    }

    if n > INLINE_MEMCPY_THRESHOLD {
        sol_memcpy(dst_u8, src_u8, n);
    } else {
        unsafe { copy_forward(dst_u8, src_u8, n) };
    }
    dst
}
