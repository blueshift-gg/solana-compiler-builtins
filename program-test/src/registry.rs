//! The builtin registry. Adding a builtin = one line in `builtins!` below plus
//! its module in `builtins/`. Keep the list sorted, one name per line, so
//! parallel additions do not conflict.

#[cfg(not(target_arch = "bpf"))]
use crate::host::Builtin;
#[cfg(target_arch = "bpf")]
use crate::wire::Reader;

/// Registry id of the `_harness` noop.
pub const HARNESS_ID: u64 = crate::wire::id("_harness");

macro_rules! builtins {
    ($($name:ident),* $(,)?) => {
        #[cfg(target_arch = "bpf")]
        #[allow(non_upper_case_globals)]
        mod ids {
            $(pub const $name: u64 = crate::wire::id(stringify!($name));)*
        }

        // Registry ids (including `_harness`) must be pairwise distinct, or
        // `dispatch` would silently route one builtin to another.
        const _: () = {
            let ids = [HARNESS_ID, $(crate::wire::id(stringify!($name)),)*];
            let mut i = 0;
            while i < ids.len() {
                let mut j = i + 1;
                while j < ids.len() {
                    assert!(ids[i] != ids[j], "registry id collision");
                    j += 1;
                }
                i += 1;
            }
        };

        /// Runs the builtin registered under `id`; `None` if `id` is unknown.
        /// Success also requires the payload to be fully consumed.
        #[cfg(target_arch = "bpf")]
        pub fn dispatch(id: u64, mode: u8, r: &mut Reader) -> Option<bool> {
            let ok = match id {
                $(ids::$name => crate::builtins::$name::run(mode, r),)*
                HARNESS_ID => harness(mode, r),
                _ => return None,
            };
            Some(ok && r.remaining().is_empty())
        }

        /// Every registered builtin, in registration (alphabetical) order.
        #[cfg(not(target_arch = "bpf"))]
        pub const BUILTINS: &[Builtin] = &[$(Builtin {
            name: stringify!($name),
            scenarios: crate::builtins::$name::scenarios,
            fuzz: crate::builtins::$name::fuzz,
        },)*];
    };
}

builtins! {
    adddf3,
    bcmp,
    divdf3,
    eqdf2,
    fixunsdfdi,
    floatundidf,
    gedf2,
    gtdf2,
    ledf2,
    ltdf2,
    memcmp,
    memcpy,
    memmove,
    memset,
    muldf3,
    multi3,
    nedf2,
    negdf2,
    subdf3,
    udivti3,
    umodti3,
    unorddf2,
}

/// The `_harness` calibration: [`crate::builtins::measure`] with nothing
/// between the two compute-meter reads; it must report 0.
#[cfg(target_arch = "bpf")]
#[inline(never)]
fn harness(mode: u8, r: &mut Reader) -> bool {
    crate::builtins::measure(mode, r, (), |()| (), ())
}

#[cfg(all(test, not(target_arch = "bpf")))]
mod tests {
    /// The `builtins!` list is sorted (and so free of duplicates).
    #[test]
    fn sorted() {
        let names: Vec<_> = super::BUILTINS.iter().map(|b| b.name).collect();
        assert!(names.windows(2).all(|w| w[0] < w[1]), "{names:?}");
    }
}
