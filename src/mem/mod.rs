mod bcmp;
mod copy;
mod memcmp;
mod memcpy;
mod memmove;
mod memset;
mod syscalls;

pub use bcmp::bcmp;
pub use memcmp::{memcmp, INLINE_MEMCMP_THRESHOLD};
pub use memcpy::{memcpy, INLINE_MEMCPY_THRESHOLD};
pub use memmove::{memmove, INLINE_MEMMOVE_BACKWARD_THRESHOLD, INLINE_MEMMOVE_FORWARD_THRESHOLD};
pub use memset::{memset, INLINE_MEMSET_THRESHOLD};
