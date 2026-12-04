#[cfg(target_arch = "bpf")]
pub(crate) const SOL_MEMCMP: usize = 0x5FDCDE31;
#[cfg(target_arch = "bpf")]
pub(crate) const SOL_MEMCPY: usize = 0x717CC4A3;
#[cfg(target_arch = "bpf")]
pub(crate) const SOL_MEMMOVE: usize = 0x434371F8;
#[cfg(target_arch = "bpf")]
pub(crate) const SOL_MEMSET: usize = 0x3770FB22;

#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) fn sol_memcmp(a: *const u8, b: *const u8, n: usize) -> i32 {
    let mut result = 0i32;
    let syscall: unsafe extern "C" fn(*const u8, *const u8, usize, *mut i32) -> i32 =
        unsafe { core::mem::transmute(SOL_MEMCMP) };
    unsafe {
        syscall(a, b, n, &mut result as *mut i32);
    }
    result
}

#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) fn sol_memcpy(dst: *mut u8, src: *const u8, n: usize) {
    let syscall: unsafe extern "C" fn(*mut u8, *const u8, usize) =
        unsafe { core::mem::transmute(SOL_MEMCPY) };
    unsafe {
        syscall(dst, src, n);
    }
}

#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) fn sol_memmove(dst: *mut u8, src: *const u8, n: usize) {
    let syscall: unsafe extern "C" fn(*mut u8, *const u8, usize) =
        unsafe { core::mem::transmute(SOL_MEMMOVE) };
    unsafe {
        syscall(dst, src, n);
    }
}

#[cfg(target_arch = "bpf")]
#[inline(always)]
pub(crate) fn sol_memset(s: *mut u8, c: u8, n: usize) {
    let syscall: unsafe extern "C" fn(*mut u8, u8, usize) =
        unsafe { core::mem::transmute(SOL_MEMSET) };
    unsafe {
        syscall(s, c, n);
    }
}
