use core::ffi::c_void;

use super::{
    copy::{copy_backward, copy_forward},
    syscalls::sol_memmove,
};

/// Not part of the stable API (`pub` only so `program-test` can read it); may change
/// in any release.
#[cfg(target_arch = "bpf")]
#[doc(hidden)]
pub const INLINE_MEMMOVE_FORWARD_THRESHOLD: usize = 2;
// LLVM lowers two forward bytes to straight-line copies, but keeps a backward countdown loop.
/// Not part of the stable API (`pub` only so `program-test` can read it); may change
/// in any release.
#[cfg(target_arch = "bpf")]
#[doc(hidden)]
pub const INLINE_MEMMOVE_BACKWARD_THRESHOLD: usize = 1;

#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memmove(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let dst_u8 = dst.cast::<u8>();
    let src_u8 = src.cast::<u8>();

    if n > INLINE_MEMMOVE_FORWARD_THRESHOLD {
        sol_memmove(dst_u8, src_u8, n);
    } else if (dst_u8 as usize) <= (src_u8 as usize) {
        unsafe { copy_forward(dst_u8, src_u8, n) };
    } else if n > INLINE_MEMMOVE_BACKWARD_THRESHOLD {
        sol_memmove(dst_u8, src_u8, n);
    } else {
        unsafe { copy_backward(dst_u8, src_u8, n) };
    }
    dst
}
