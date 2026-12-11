use core::ffi::c_void;

use super::syscalls::sol_memcmp;

/// Not part of the stable API (`pub` only so `program-test` can read it); may change
/// in any release.
#[cfg(target_arch = "bpf")]
#[doc(hidden)]
pub const INLINE_MEMCMP_THRESHOLD: usize = 32;

#[cfg(target_arch = "bpf")]
#[cfg_attr(feature = "weak-linkage", linkage = "weak_odr")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    compare(a, b, n)
}

/// `memcmp`'s body, inlined into both `memcmp` and `bcmp` so that each export is a
/// standalone copy (`bcmp` does not call `memcmp`; their bytes are identical).
#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(super) unsafe fn compare(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    let a = a.cast::<u8>();
    let b = b.cast::<u8>();

    if n > INLINE_MEMCMP_THRESHOLD {
        sol_memcmp(a, b, n)
    } else {
        // No operator here depends on the build's overflow checks. `i + 8` cannot
        // overflow (`n <= INLINE_MEMCMP_THRESHOLD`); `strict_add`'s dead overflow
        // edge, which LLVM removes, still steers it to the proved loop, while
        // `wrapping_add` compiles to another, dearer for short inputs.
        let mut i = 0usize;
        while i.strict_add(8) <= n {
            let wa = unsafe { core::ptr::read_unaligned(a.add(i) as *const u64) };
            let wb = unsafe { core::ptr::read_unaligned(b.add(i) as *const u64) };
            if wa != wb {
                break;
            }
            i = i.wrapping_add(8);
        }

        while i < n {
            if unsafe { *a.add(i) != *b.add(i) } {
                return unsafe { (*a.add(i) as i32).wrapping_sub(*b.add(i) as i32) };
            }
            i = i.wrapping_add(1);
        }

        0
    }
}
