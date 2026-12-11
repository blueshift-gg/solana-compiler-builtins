# Libcalls: proved and to do

Every libcall a Rust program built for sBPF v3 can call with the canonical toolchain
(`nightly-2026-11-24`, LLVM 23.1.6; `sbpf-linker` 0.2.8; target `bpfel-unknown-none`,
`--bpf-allows-libcalls`, `codegen-units = 1`, overflow checks on). The probe is a
`cdylib` built with `lto = "fat"`; the list is the same with `lto = "off"`, which is
what the harness gets (`program-test` is also a `lib`, so rustc does not apply its
`lto = "fat"`; see the README). The list
is checked in CI: `make libcall-probe` builds [`libcall-probe/`](../libcall-probe/src/lib.rs),
a crate of about 1300 functions, one per primitive integer, float and memory
operation, collects every libcall it calls, and fails unless that set is exactly this
list. An entry marked `(not emitted)` is exported but never called by this toolchain.
After a toolchain bump, `make libcall-probe` lists what changed. The symbols are the
same at `opt-level` 3, `s` and `z` (`CARGO_PROFILE_RELEASE_OPT_LEVEL=s make
libcall-probe`).

A checked box is a libcall this crate exports and proves: `make libcall-check` fails
unless the checked boxes are exactly the functions `src/` exports, each with a `Verified`
theorem at its extracted entry listed in `lean/proved.txt`. An unchecked box is to do.
A codegen libcall that this crate does not define has only upstream `compiler_builtins`'
definition. With rustc's LTO (`lto = "fat"` or `"thin"` in a `cdylib`) that definition is
gone before codegen emits the call, so the program fails to link (`Symbol X is missing`);
without it (`lto = "off"`, or a crate that is also a `lib`, like the harness) the call
links to that unverified code. So the unchecked codegen libcalls are unavailable or
unverified today.
The ones called directly in IR (`memcmp`, `cbrt`, `cbrtf`, `fdim`, `fdimf`) resolve
from unverified upstream code when no strong definition is linked.

## Memory

- [x] `memcpy`: `copy_nonoverlapping`, `copy_from_slice`, large struct moves
- [x] `memmove`: `ptr::copy`, `copy_within`
- [x] `memset`: `write_bytes`, `fill`, large zeroing
- [x] `memcmp`: slice and `str` `==`, slice `cmp`
- [x] `bcmp` (not emitted): exported for other toolchains

## 128-bit integers

- [x] `__multi3`: `u128`/`i128` `*`; also checked/overflowing/saturating `u64`/`i64` mul and `pow`
- [x] `__udivti3`: `u128` `/`, `ilog10`, `isqrt`
- [x] `__umodti3`: `u128` `%`
- [x] `__divti3`: `i128` `/`, `div_euclid`
- [x] `__modti3`: `i128` `%`, `rem_euclid`

Signed `/` and `%` on 8 to 64 bits are a compile error (`unsupported signed division`),
not a libcall.

## f64 arithmetic

- [x] `__adddf3`: `+`
- [x] `__subdf3`: `-`
- [x] `__muldf3`: `*`
- [x] `__divdf3`: `/`, `recip`
- [x] `__negdf2` (not emitted): negation is a sign-bit xor
- [x] `__powidf2`: `powi`
- [x] `fmod`: `%`, `rem_euclid`, `div_euclid`
- [x] `fma`: `mul_add`
- [x] `sqrt`: `sqrt`
- [x] `floor`: `floor`
- [x] `ceil`: `ceil`
- [x] `trunc`: `trunc`, `fract`, `div_euclid`
- [x] `round`: `round`
- [x] `rint`: `round_ties_even`
- [x] `fminimum_num`: `min`
- [x] `fmaximum_num`: `max`
- [x] `fminimum`: `minimum`
- [x] `fmaximum`: `maximum`
- [x] `cbrt`: `cbrt` (called in IR; this crate's strong, correctly rounded definition replaces upstream libm's)
- [x] `fdim`: `abs_sub` (deprecated; called in IR, this crate's strong definition replaces upstream libm's)

## f64 comparison

- [x] `__gedf2`: `>=`, `partial_cmp`, saturating float-to-int `as`
- [x] `__gtdf2`: `>`, `clamp`, saturating float-to-int `as`
- [x] `__ltdf2`: `<`, `clamp`
- [x] `__ledf2`: `<=`, `partial_cmp`
- [x] `__eqdf2`: `==`
- [x] `__nedf2`: `!=`
- [x] `__unorddf2`: `is_nan`, `clamp`, float-to-signed-int `as`

## f64 conversion

- [x] `__fixunsdfdi`: f64 to `u8`..`u64`
- [x] `__floatundidf`: `u64` to f64
- [x] `__fixdfdi`: f64 to `i8`..`i64`
- [x] `__floatdidf`: `i64` to f64
- [x] `__floatsidf`: `i8`..`i32` to f64
- [x] `__floatunsidf`: `u8`..`u32` to f64
- [x] `__extendsfdf2`: f32 to f64
- [x] `__truncdfsf2`: f64 to f32

## 128-bit integer and float

- [x] `__fixunsdfti`: f64 to `u128`
- [x] `__fixdfti`: f64 to `i128`
- [x] `__fixunssfti`: f32 to `u128`
- [x] `__fixsfti`: f32 to `i128`
- [x] `__floatuntidf`: `u128` to f64
- [x] `__floattidf`: `i128` to f64
- [x] `__floatuntisf`: `u128` to f32
- [x] `__floattisf`: `i128` to f32

## f32

- [x] `__addsf3`: `+`
- [x] `__subsf3`: `-`
- [x] `__mulsf3`: `*`
- [x] `__divsf3`: `/`, `recip`
- [x] `__powisf2`: `powi`
- [x] `fmodf`: `%`, `rem_euclid`, `div_euclid`
- [x] `fmaf`: `mul_add`
- [x] `sqrtf`: `sqrt`
- [x] `floorf`: `floor`
- [x] `ceilf`: `ceil`
- [x] `truncf`: `trunc`, `fract`, `div_euclid`
- [x] `roundf`: `round`
- [x] `rintf`: `round_ties_even`
- [x] `fminimum_numf`: `min`
- [x] `fmaximum_numf`: `max`
- [x] `fminimumf`: `minimum`
- [x] `fmaximumf`: `maximum`
- [x] `cbrtf`: `cbrt` (called in IR; this crate's strong, correctly rounded definition replaces upstream libm's)
- [x] `fdimf`: `abs_sub` (deprecated; called in IR, this crate's strong definition replaces upstream libm's)
- [x] `__gesf2`: `>=`, `partial_cmp`, saturating float-to-int `as`
- [x] `__gtsf2`: `>`, `clamp`, saturating float-to-int `as`
- [x] `__ltsf2`: `<`, `clamp`
- [x] `__lesf2`: `<=`, `partial_cmp`
- [x] `__eqsf2`: `==`
- [x] `__nesf2`: `!=`
- [x] `__unordsf2`: `is_nan`, `clamp`, float-to-signed-int `as`
- [x] `__fixunssfdi`: f32 to `u8`..`u64`
- [x] `__fixsfdi`: f32 to `i8`..`i64`
- [x] `__floatundisf`: `u64` to f32
- [x] `__floatunsisf`: `u8`..`u32` to f32
- [x] `__floatdisf`: `i64` to f32
- [x] `__floatsisf`: `i8`..`i32` to f32
