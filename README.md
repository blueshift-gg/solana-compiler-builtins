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
| 64-bit floating-point comparisons | `__gedf2`, `__gtdf2` |

## Layout

Builtins are organized by category into separate files, one symbol per file:

- **`src/mem/`**: Memory operations (`memcmp`, `bcmp`, `memcpy`, `memmove`, `memset`)
  - Shared helpers: `syscalls.rs` (Solana syscall definitions), `copy.rs` (copy utilities)
- **`src/int/`**: 128-bit integer operations (`__multi3`, `__udivti3`, `__umodti3`)
  - Shared helpers: `udivmod128.rs` (division and modulo implementation)
- **`src/float/`**: 64-bit floating-point operations (`__adddf3`, `__subdf3`, `__negdf2`, `__muldf3`, `__divdf3`, `__floatundidf`, `__fixunsdfdi`, `__gedf2`, `__gtdf2`)
  - Shared helpers: `common.rs` (common float operations), `cmp.rs` (comparison operations)

## Checking a refactor

To check that a refactor did not change the generated code:

1. On the base revision, before refactoring, run `make fingerprint`. This writes `program-test/fingerprint.txt` (git-ignored).
2. After refactoring, run `make fingerprint-check`.

Results:

- `identical`: the `.so` is byte-for-byte the same.
- `MISMATCH` (exit 1): anything else. If the sorted instruction listing and the non-code bytes still match, a note says so, but that does not show the code was only reordered: branch and call targets are not compared, so control flow may have changed. Diff the disassemblies (`llvm-objdump -d --no-show-raw-insn`) to review the change.

Also run `make program-test-weak` to check the `weak-linkage` build.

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

## Contributing

Missing a compiler builtin or have an idea to improve performance? [Open an issue](https://github.com/blueshift-gg/solana-compiler-builtins/issues). Contributions are welcome! See [CONTRIBUTING.md](CONTRIBUTING.md) for the test and CU baseline workflow.

## License

Licensed under the [MIT License](LICENSE).
