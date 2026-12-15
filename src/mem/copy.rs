#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) unsafe fn copy_forward(dst: *mut u8, src: *const u8, n: usize) {
    let mut i = 0usize;
    while i.wrapping_add(8) <= n {
        let w = unsafe { core::ptr::read_unaligned(src.add(i) as *const u64) };
        unsafe { core::ptr::write_unaligned(dst.add(i) as *mut u64, w) };
        i = i.wrapping_add(8);
    }

    while i < n {
        unsafe { *dst.add(i) = *src.add(i) };
        i = i.wrapping_add(1);
    }
}

#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) unsafe fn copy_backward(dst: *mut u8, src: *const u8, n: usize) {
    let mut i = n;
    while i >= 8 {
        i = i.wrapping_sub(8);
        let w = unsafe { core::ptr::read_unaligned(src.add(i) as *const u64) };
        unsafe { core::ptr::write_unaligned(dst.add(i) as *mut u64, w) };
    }

    while i > 0 {
        i = i.wrapping_sub(1);
        unsafe { *dst.add(i) = *src.add(i) };
    }
}
