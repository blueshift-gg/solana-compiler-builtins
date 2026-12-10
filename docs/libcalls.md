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
- [ ] `__divti3`: `i128` `/`, `div_euclid`
- [ ] `__modti3`: `i128` `%`, `rem_euclid`

Signed `/` and `%` on 8 to 64 bits are a compile error (`unsupported signed division`),
not a libcall.

## f64 arithmetic

- [x] `__adddf3`: `+`
- [x] `__subdf3`: `-`
- [x] `__muldf3`: `*`
- [x] `__divdf3`: `/`, `recip`
- [x] `__negdf2` (not emitted): negation is a sign-bit xor
- [ ] `__powidf2`: `powi`
- [ ] `fmod`: `%`, `rem_euclid`
- [ ] `fma`: `mul_add`
- [ ] `sqrt`: `sqrt`
- [ ] `floor`: `floor`
- [ ] `ceil`: `ceil`
- [ ] `trunc`: `trunc`, `fract`
- [ ] `round`: `round`
- [ ] `rint`: `round_ties_even`
- [ ] `fminimum_num`: `min`
- [ ] `fmaximum_num`: `max`
- [ ] `fminimum`: `minimum`
- [ ] `fmaximum`: `maximum`
- [ ] `cbrt`: `cbrt` (resolves from upstream libm today)
- [ ] `fdim`: `abs_sub` (deprecated; resolves from upstream libm today)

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
- [ ] `__fixdfdi`: f64 to `i8`..`i64`
- [ ] `__floatdidf`: `i64` to f64
- [ ] `__floatsidf`: `i8`..`i32` to f64
- [ ] `__floatunsidf`: `u8`..`u32` to f64
- [ ] `__extendsfdf2`: f32 to f64
- [ ] `__truncdfsf2`: f64 to f32

## 128-bit integer and float

- [ ] `__fixunsdfti`: f64 to `u128`
- [ ] `__fixdfti`: f64 to `i128`
- [ ] `__fixunssfti`: f32 to `u128`
- [ ] `__fixsfti`: f32 to `i128`
- [ ] `__floatuntidf`: `u128` to f64
- [ ] `__floattidf`: `i128` to f64
- [ ] `__floatuntisf`: `u128` to f32
- [ ] `__floattisf`: `i128` to f32

## f32

- [ ] `__addsf3`
- [ ] `__subsf3`
- [ ] `__mulsf3`
- [ ] `__divsf3`
- [ ] `__powisf2`
- [ ] `fmodf`
- [ ] `fmaf`
- [ ] `sqrtf`
- [ ] `floorf`
- [ ] `ceilf`
- [ ] `truncf`
- [ ] `roundf`
- [ ] `rintf`
- [ ] `fminimum_numf`
- [ ] `fmaximum_numf`
- [ ] `fminimumf`
- [ ] `fmaximumf`
- [ ] `cbrtf` (resolves from upstream libm today)
- [ ] `fdimf` (resolves from upstream libm today)
- [ ] `__gesf2`
- [ ] `__gtsf2`
- [ ] `__ltsf2`
- [ ] `__lesf2`
- [ ] `__eqsf2`
- [ ] `__nesf2`
- [ ] `__unordsf2`
- [ ] `__fixunssfdi`
- [ ] `__fixsfdi`
- [ ] `__floatundisf`
- [ ] `__floatunsisf`
- [ ] `__floatdisf`
- [ ] `__floatsisf`
