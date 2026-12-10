# Changelog

All notable changes to this project are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## Unreleased

### Fixed

- `__divdf3` returned ±0 instead of ±`f64::MIN_POSITIVE` when a subnormal quotient rounds up to the smallest normal (for example `f64::from_bits(0x001f_ffff_ffff_ffff) / 2.0`). It affects every release, v0.1.0 through v0.3.0. The rounding tail masked the significand for every result, which dropped the carry into the exponent field; it now adds the rounded significand to the biased exponent, so the carry lands in the exponent. The `round_up_to_min_positive` scenario pins the example.

### Added

- `__ltdf2`, `__ledf2`, `__eqdf2`, `__nedf2` and `__unorddf2`, the libcalls of f64 `<`, `<=`, `==`, `!=` and `is_nan`, which failed to link before (`Symbol X is missing`). They return compiler-builtins' values as an `i64` (`-1`/`0`/`1`, `1` when unordered; `__unorddf2` `1`/`0`), and are proved in Lean against the IEEE predicates of `lean/Ieee754` for the 64-bit and the 32-bit reading of the result.
- A compute-unit (CU) test suite (`program-test`) with per-builtin baselines in `program-test/cu/`.
- Lean 4 proofs (`lean/`) that the canonical test build's bytecode of every builtin meets its spec, including a compute-unit bound that is exact (some input uses it); see the README.

### Changed

- The arithmetic of every builtin except `__muldf3` and `__divdf3` no longer depends on the program's `overflow-checks`: plain operators are `wrapping_*` (or `strict_*`/`unchecked_*` where that keeps the proved bytecode), so a build with checks on and one with them off get the same bytes for those builtins. The canonical bytecode is unchanged except `__adddf3`, whose subnormal-result path is 1 CU cheaper (the `__adddf3` and `__subdf3` bounds go from 237 and 241 to 236 and 240).
- Every builtin's spec is split into its semantics (`<name>Sem`: precondition, result, footprint), which `<name>_correct` proves as the statement every build must meet (`Correct`, `lean/Builtins/Correct.lean`), and the harness build's tight CU bound, which `<name>_verified` proves as before. The preconditions are uniform: pointer arguments of `memcpy`, `memmove`, `memset`, `memcmp` and `bcmp` must lie outside the callee's own stack frame and the frames above it (`OffScratch`, replacing `memcmp`'s narrower `SlotFree`), and every builtin may assume a valid stack frame (`FrameOk`, `StackOk`). `libcall-check` requires both theorems, `specs.txt` fingerprints the semantics and the bound separately, and `spec-check` checks that the pre rejects pointers into the stack scratch. A second compilation of `memcmp`/`bcmp` (another program's 78-slot copy) is proved against the same semantics (`lean/Builtins/Example/`).

- The CU-tightness proofs of `__udivti3`, `__umodti3`, `__adddf3`, `__subdf3`, `__muldf3` and `__divdf3` run the worst input in the kernel (it runs out of CUs one below the bound) instead of checking pasted machine states symbolically; the exact-cost witness theorems (`*.Worst.cu`, `subdf3_cu`) and `proof-aid states` are gone, the bound refutations are unchanged.
- `__divdf3` is about 8× cheaper: the normal-operand case drops from 880 to 108 CU. See [docs/perf/divdf3.md](docs/perf/divdf3.md).
- Each builtin has its own source file under `src/{mem,int,float}/`.
- The sBPF v3 Lean model, the proof framework (triples, the VC generator, the no-vacuity lemmas), `sbpf-run`, the generic differential tester with its regression cases, and `docs/sbpf-v3-semantics.md` moved to a separate repository, [sbpf-lean](https://github.com/blueshift-gg/sbpf-lean), which `lean/` and `xtask` now depend on. The builtin proofs and the builtin-specific tooling stay here.
- The `INLINE_*_THRESHOLD` constants (`INLINE_MEMCMP_THRESHOLD`, `INLINE_MEMCPY_THRESHOLD`, `INLINE_MEMMOVE_FORWARD_THRESHOLD`, `INLINE_MEMMOVE_BACKWARD_THRESHOLD`, `INLINE_MEMSET_THRESHOLD`) are now `pub` at the crate root (bpf only) so the test harness can read them. They are `#[doc(hidden)]` and not part of the stable API: their values and names may change in any release.
