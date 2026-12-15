use core::ffi::c_void;

use super::syscalls::sol_memset;

/// Not part of the stable API (`pub` only so `program-test` can read it); may change
/// in any release.
#[cfg(target_arch = "bpf")]
#[doc(hidden)]
pub const INLINE_MEMSET_THRESHOLD: usize = 2;

#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memset(s: *mut c_void, c: i32, n: usize) -> *mut c_void {
    let s_u8 = s.cast::<u8>();
    let c = c as u8;

    if n > INLINE_MEMSET_THRESHOLD {
        sol_memset(s_u8, c, n);
    } else {
        let pattern = (c as u64).wrapping_mul(0x0101_0101_0101_0101);
        let mut i = 0usize;
        while i.wrapping_add(8) <= n {
            unsafe { core::ptr::write_unaligned(s_u8.add(i) as *mut u64, pattern) };
            i = i.wrapping_add(8);
        }

        while i < n {
            unsafe { *s_u8.add(i) = c };
            i = i.wrapping_add(1);
        }
    }
    s
}
