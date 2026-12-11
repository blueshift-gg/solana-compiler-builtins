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
    addsf3,
    bcmp,
    cbrt,
    cbrtf,
    ceil,
    ceilf,
    divdf3,
    divsf3,
    divti3,
    eqdf2,
    eqsf2,
    extendsfdf2,
    fdim,
    fdimf,
    fixdfdi,
    fixdfti,
    fixsfdi,
    fixsfti,
    fixunsdfdi,
    fixunsdfti,
    fixunssfdi,
    fixunssfti,
    floatdidf,
    floatdisf,
    floatsidf,
    floatsisf,
    floattidf,
    floattisf,
    floatundidf,
    floatundisf,
    floatunsidf,
    floatunsisf,
    floatuntidf,
    floatuntisf,
    floor,
    floorf,
    fma,
    fmaf,
    fmaximum,
    fmaximum_num,
    fmaximum_numf,
    fmaximumf,
    fminimum,
    fminimum_num,
    fminimum_numf,
    fminimumf,
    fmod,
    fmodf,
    gedf2,
    gesf2,
    gtdf2,
    gtsf2,
    ledf2,
    lesf2,
    ltdf2,
    ltsf2,
    memcmp,
    memcpy,
    memmove,
    memset,
    modti3,
    muldf3,
    mulsf3,
    multi3,
    nedf2,
    negdf2,
    nesf2,
    powidf2,
    powisf2,
    rint,
    rintf,
    round,
    roundf,
    sqrt,
    sqrtf,
    subdf3,
    subsf3,
    trunc,
    truncdfsf2,
    truncf,
    udivti3,
    umodti3,
    unorddf2,
    unordsf2,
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
