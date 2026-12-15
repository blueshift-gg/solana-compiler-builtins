#![cfg_attr(target_arch = "bpf", no_std)]
#![cfg_attr(all(target_arch = "bpf", feature = "weak-linkage"), feature(linkage))]

#[cfg(target_arch = "bpf")]
mod float;
#[cfg(target_arch = "bpf")]
mod int;
#[cfg(target_arch = "bpf")]
mod mem;

#[cfg(target_arch = "bpf")]
pub use int::__divti3;
#[cfg(target_arch = "bpf")]
pub use int::__modti3;
#[cfg(target_arch = "bpf")]
pub use int::__multi3;
#[cfg(target_arch = "bpf")]
pub use int::__udivti3;
#[cfg(target_arch = "bpf")]
pub use int::__umodti3;
#[cfg(target_arch = "bpf")]
pub use mem::bcmp;
#[cfg(target_arch = "bpf")]
pub use mem::memcmp;
#[cfg(target_arch = "bpf")]
pub use mem::memcpy;
#[cfg(target_arch = "bpf")]
pub use mem::memmove;
#[cfg(target_arch = "bpf")]
pub use mem::memset;
#[cfg(target_arch = "bpf")]
pub use mem::INLINE_MEMCMP_THRESHOLD;
#[cfg(target_arch = "bpf")]
pub use mem::INLINE_MEMCPY_THRESHOLD;
#[cfg(target_arch = "bpf")]
pub use mem::INLINE_MEMMOVE_BACKWARD_THRESHOLD;
#[cfg(target_arch = "bpf")]
pub use mem::INLINE_MEMMOVE_FORWARD_THRESHOLD;
#[cfg(target_arch = "bpf")]
pub use mem::INLINE_MEMSET_THRESHOLD;
