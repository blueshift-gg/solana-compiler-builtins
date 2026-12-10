# solana-compiler-builtins

Compiler builtins optimized for the Solana Virtual Machine (SVM).

This crate provides SVM-optimized implementations of compiler-generated operations, including software implementations of intrinsics not natively supported by the SVM.

## Supported Symbols

| Category | Symbols |
| --- | --- |
| Memory | `memcmp`, `bcmp`, `memcpy`, `memmove`, `memset` |
| 128-bit integer arithmetic | `__multi3`, `__udivti3`, `__umodti3` |
| 64-bit floating-point arithmetic | `__adddf3`, `__subdf3`, `__negdf2`, `__muldf3`, `__divdf3` |
| 64-bit floating-point conversions | `__floatundidf`, `__fixunsdfdi` |
| 64-bit floating-point comparisons | `__gedf2`, `__gtdf2`, `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2`, `__unorddf2` |

Each is proved in Lean against its compiled bytecode (see [Proofs](#proofs)). [docs/libcalls.md](docs/libcalls.md) lists every libcall the toolchain can emit for sBPF v3, proved or still to do.

## Layout

Builtins are organized by category into separate files, one symbol per file:

- **`src/mem/`**: Memory operations (`memcmp`, `bcmp`, `memcpy`, `memmove`, `memset`)
  - Shared helpers: `syscalls.rs` (Solana syscall definitions), `copy.rs` (copy utilities)
- **`src/int/`**: 128-bit integer operations (`__multi3`, `__udivti3`, `__umodti3`)
  - Shared helpers: `udivmod128.rs` (division and modulo implementation)
- **`src/float/`**: 64-bit floating-point operations (`__adddf3`, `__subdf3`, `__negdf2`, `__muldf3`, `__divdf3`, `__floatundidf`, `__fixunsdfdi`, `__gedf2`, `__gtdf2`, `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2`, `__unorddf2`)
  - Shared helpers: `common.rs` (common float operations), `cmp.rs` (comparison operations)

## Checking a refactor

To check that a refactor did not change the generated code:

1. On the base revision, before refactoring, run `make fingerprint`. This writes `program-test/fingerprint.txt` (git-ignored).
2. After refactoring, run `make fingerprint-check`.

Results:

- `identical`: the `.so` is byte-for-byte the same.
- `MISMATCH` (exit 1): anything else. If the sorted instruction listing and the non-code bytes still match, a note says so, but that does not show the code was only reordered: branch and call targets are not compared, so control flow may have changed. Diff the disassemblies (`llvm-objdump -d --no-show-raw-insn`) to review the change.

Also run `make program-test-weak` to check the `weak-linkage` build.

## Proofs

`lean/` proves in Lean 4 that the sBPF v3 bytecode of the canonical `program-test` build (pinned nightly, `sbpf-linker` 0.2.8, `codegen-units = 1`, overflow checks on; its `lto = "fat"` has no effect, because `program-test` is also a `lib`, so `sbpf-linker` links the crates as with `lto = "off"`) of every builtin (`__multi3`, `__adddf3`, `__subdf3`, `__negdf2`, `__muldf3`, `__divdf3`, `__floatundidf`, `__fixunsdfdi`, `__gedf2`, `__gtdf2`, `__ledf2`, `__ltdf2`, `__eqdf2`, `__nedf2`, `__unorddf2`, `memcpy`, `memmove`, `memset`, `memcmp`, `bcmp`, `__udivti3` and `__umodti3`) meets its spec for every input that satisfies the spec's precondition. That covers the result, return to the caller, the calling convention and a compute-unit bound. Each spec has two parts: the semantics (precondition, result, memory footprint), which every build of the libcall must meet whatever it costs (`<name>_correct`), and the harness build's exact compute-unit bound (`<name>_verified`). The preconditions assume only what holds at every call (a valid stack frame; pointer arguments outside the callee's own stack frame), not what the harness build happens to need. The proofs rest on a trusted base: Lean's kernel with its three standard axioms; the Lean sBPF v3 model and syscall specs ([sbpf-lean](https://github.com/blueshift-gg/sbpf-lean), a dependency of `lean/` and `xtask`), which are differentially tested against `solana-sbpf` 0.23.0 and `solana-syscalls` 4.3.0 but not proved; the extraction of the bytes from the canonical build (pinned nightly and `sbpf-linker`; CI regenerates them and fails on a difference); and the specs themselves. The crate ships source, so the bytecode in your program comes from your build, and the proofs cover it only where it is the same bytes. Every export is `#[inline(never)]`, so LTO keeps each libcall a function of its own, but that function can still compile differently in your program: in a small test program built with the canonical toolchain and flags, `bcmp` (slice `==`) came out 78 slots against the harness's 83, while `__udivti3`, `__umodti3`, `__adddf3`, `__muldf3`, `__gtdf2` and `memcpy` were identical. To check your own program, link it with `scripts/sbpf-linker-asm.sh` (set it as the `linker` of `bpfel-unknown-none` in your `.cargo/config.toml`, in place of `sbpf-linker`), which also writes the program's assembly listing, with function names, next to the `.so` rustc links (`find target -name 'lib<name>.so.s'`). Then run `make verify-so SO=path/to/your_program.so ASM=path/to/your_program.so.s` in a checkout of this repository at the version you depend on. It checks the listing against the `.so`, looks each libcall up by name, and reports it as proved (the same bytes, calling the same proved callees), different (unproved; the check fails, and the helpers it calls are named) or absent (no function of that name). Without `ASM` the `.so` alone (it has no symbols) only allows a best-effort search by likeness, in which a libcall changed beyond recognition reports as absent; see [CONTRIBUTING.md](CONTRIBUTING.md#verifying-a-programs-libcalls). A different copy can be proved against the same semantics: `lean/Builtins/Example/` does so for the test program's `bcmp`, and `make prove-so SO=... ASM=...` does so automatically for the copies it supports. Some preconditions are obligations on the caller, such as `memcpy`'s non-overlapping ranges: `dst == src` with `n > 2` aborts in the VM, although LLVM's `llvm.memcpy` contract allows equal pointers, so a program whose codegen emits `memcpy(p, p, n)` would abort. [CONTRIBUTING.md](CONTRIBUTING.md#proofs-lean) lists them, along with the proof workflow.

## Overriding a builtin

Enable the `weak-linkage` feature to declare the builtins `weak_odr`. You can then replace any of them by defining the same symbol in your program or in one of its dependencies, as LLVM takes a strong definition over a weak one:

```toml
solana-compiler-builtins = { version = "0.3", features = ["weak-linkage"] }
```

```rust
#[unsafe(no_mangle)]
pub unsafe fn __multi3(a: i128, b: i128) -> i128 {
    // ...
}
```

Without the feature, builtins are strong so a second definition will result in a `symbol multiply defined` link error.

The proofs cover this crate's builtins, not overrides: with the feature, a symbol defined elsewhere (by your program, or by upstream `compiler_builtins`, whose `weak` definitions fat LTO links first) is not this crate's code, and `make verify-so ... ASM=...` reports it as different.

## Contributing

Missing a compiler builtin or have an idea to improve performance? [Open an issue](https://github.com/blueshift-gg/solana-compiler-builtins/issues). Contributions are welcome! See [CONTRIBUTING.md](CONTRIBUTING.md) for the test and CU baseline workflow.

## License

Licensed under the [MIT License](LICENSE).
