use core::ffi::c_void;

use super::{copy::copy_forward, syscalls::sol_memcpy};

#[cfg(target_arch = "bpf")]
#[doc(hidden)]
pub const INLINE_MEMCPY_THRESHOLD: usize = 2;

#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let dst_u8 = dst.cast::<u8>();
    let src_u8 = src.cast::<u8>();

    if n > INLINE_MEMCPY_THRESHOLD {
        sol_memcpy(dst_u8, src_u8, n);
    } else {
        unsafe { copy_forward(dst_u8, src_u8, n) };
    }
    dst
}
