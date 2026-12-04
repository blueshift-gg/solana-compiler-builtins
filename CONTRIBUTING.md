# Contributing

## Changing a builtin

Each builtin has one source file under `src/{mem,int,float}/` and one test module under `program-test/src/builtins/`. Its compute-unit (CU) cost is recorded in `program-test/cu/<name>.txt`, one `name cu` line per scenario, sorted. CI compares them exactly.

The baselines come from `sbpf-linker` 0.2.8 (`cargo install sbpf-linker --version 0.2.8 --locked`); another version can change every CU and byte. The `make` targets that build the harness check `sbpf-linker --version`: a mismatch fails `cu-bless` and `fingerprint`, and only warns for the others unless `CI` is set, as on GitHub Actions, where it fails.

1. Edit `src/<group>/<name>.rs`.
2. Run `make program-test`. It builds the test program, runs the scenarios in Mollusk, checks results against the host's answers, compares CUs with the baselines and then runs the differential fuzzer in release mode (4096 iterations per builtin, as in CI; a few seconds). A CU change fails `cu_baselines` and prints a table of `baseline -> measured (delta)`.
3. If the change is intended, run `make cu-bless` and commit the updated `program-test/cu/<name>.txt`.
4. Run `make fuzz` locally for a long differential run (20000 iterations per builtin). Set `FUZZ_ITERS` to change the count of either target, and `FUZZ_SEED` (`0x…` hex or decimal) to change the base seed, default `0x5EED_CAFE_F00D_D00D`. Each builtin is seeded with `FUZZ_SEED ^ wire::id(name)`, so builtins draw independent streams and adding one does not change the others' inputs. `FUZZ_ONLY=divdf3,muldf3` restricts the run to those builtins (an unknown name or an empty list fails). A failure prints the seed; rerun with it to reproduce. Plain `cargo test` in `program-test` runs the fuzzer in debug with 256 iterations.
   For a float builtin (`src/float/`), also run `make float-model`. It compiles the float sources on the host (`program-test/tests/float_model.rs`) and compares them with the host's native operations: every exponent (pair) with sampled significands, plus `FLOAT_MODEL_DRAWS` (default 10^8; only `make float-model` reads it) draws per builtin aimed at rounding midpoints, subnormal results, `MIN_POSITIVE` and overflow (a few seconds). `make program-test` runs a 2^20-draw slice of it. Keep the float sources free of item-level `cfg`s (only `no_mangle` is bpf-gated) so the host can include them.
5. Run `make format clippy program-test-weak` too. `format` and `clippy` cover `program-test` and `xtask` as well as the crate. The bpf pass of `make clippy` builds `core` and `alloc` from source, so it needs the `rust-src` component (`rustup component add rust-src --toolchain <NIGHTLY_TOOLCHAIN>`).
6. Open the PR. The diff of the baseline files is the CU diff reviewers see.

### Nightly fuzzing

`.github/workflows/fuzz.yml` runs every night with a fresh random seed (scheduled workflows run only from the default branch; start one on any branch with "Run workflow", optionally giving a seed and an iteration multiplier). Each job prints its seed and writes the exact repro command to the run's summary. To reproduce a failure, run that command locally:

- builtin fuzz: `FUZZ_SEED=0x… FUZZ_ITERS=1000000 make fuzz` (1,000,000 iterations per builtin; the failure message names the builtin and iteration, and `FUZZ_ONLY=<name>` skips the others).
- float model sweep: `FLOAT_MODEL_SEED=0x… FLOAT_MODEL_DRAWS=2000000000 make float-model` (2·10^9 draws per builtin; `FLOAT_MODEL_ONLY=<name>` restricts it, and the table prints the first mismatching input of each class).

### Comparing CUs with another revision

`make cu-diff BASE=<ref>` (or `cargo xtask cu-diff <base-ref> [name…]`) prints, for each scenario of `program-test/cu/<name>.txt`, `name  base  head  delta` against the file at `<ref>` (`new` or `removed` where a side is missing), the per-file sum, and `sum (common)`, the sum over the scenarios present on both sides (so added or removed scenarios do not skew the comparison). Name arguments restrict it to those baseline files (`NAMES="divdf3 muldf3"` with make). `--markdown` prints only the new, removed and changed scenarios, with each such file's sums, as Markdown tables.

`xtask` (`xtask/`, a standalone crate run as `cargo xtask <task>` from the repository root through the alias in `.cargo/config.toml`) needs a stable Rust toolchain. It reads the base revision's files with `git show` and parses the baselines with the same code as `program-test/tests/cu.rs` (`program_test::host::baseline`). `make xtask-test` runs its tests.

### The CU gate

On pull requests the `CU gate` workflow (`.github/workflows/cu-gate.yml`) runs `cargo xtask cu-check origin/<base>` (`make cu-check BASE=<ref>` locally), which fails if any baseline value is higher than on the base branch, if a scenario of the base branch is missing (renamed or deleted), or if a baseline file of the base branch is missing (it lists the scenarios that disappeared). Otherwise renaming a scenario would hide an increase. New scenarios and new baseline files do not count. If an increase, rename or removal is intended (for example a correctness fix, or a scenario renamed to say what it tests), explain it in the PR and add the `cu-regression-ok` label. The workflow also triggers when a label is added or removed, so toggling the label re-runs only that job, and the check is skipped while the label is present. The job also writes `cu-diff --markdown` against the base to its summary. `<base>` is the PR's base branch, so a PR stacked on another PR is compared with that PR's branch. The check only compares the committed baseline files; `make program-test` (the Tests job) guarantees they match the measured CU.

### Reading the numbers

- The CU number is the builtin call's own cost, measured in the program between two `sol_remaining_compute_units` reads. It does not include decoding, dispatch or other builtins. It is therefore independent of the other builtins, so parallel PRs touching different builtins do not conflict on baselines.
- Baselines are comparable within one builtin, not across signatures. Each signature carries a fixed spill and reload overhead around the call.
- The `fixed_*` memory scenarios measure LLVM's inline expansion of the intrinsic (`copy_nonoverlapping`, `copy`, `write_bytes`, slice comparison) for a compile-time length, not our builtin. They exist to tune the `INLINE_*_THRESHOLD` constants. Do not compare them with the `dyn_*` / `fwd_*` / `bwd_*` / `eq_*` / `ne_*` scenarios, which call the exported symbol with a runtime length. The dynamic scenario lengths must include each threshold `T`, `T + 1` and (if `T > 0`) `T - 1`; a const check in each module fails the build otherwise.
- `_harness.txt` calibrates the measurement itself and must stay 0.

### The timed window

Tools that read the test program's disassembly rely on this; keep it true when you add a builtin (details in `program-test/src/builtins/mod.rs`):

- The builtin is the only `call` or `callx` between the two `sol_remaining_compute_units` syscalls (murmur3 hash `0xEDEF5AEE`). The rest of the window is argument and result moves, spills and reloads (plus the zero-divisor test of `udivti3`/`umodti3`).
- A `callx` target is an `lddw` constant (the symbol's address), stored to a stack slot through `black_box` before the window and reloaded from it inside.
- `fixed_*` windows call the `fixed::<N>` wrapper, not the builtin.

### Pure refactors

If the generated code should not change, use `make fingerprint` on the base revision and `make fingerprint-check` after the refactor. See "Checking a refactor" in the README. Also run `make program-test-weak`.

## Adding a builtin

1. Add `src/<group>/<name>.rs` and declare it in the group's `mod.rs`, as the other builtins are.
2. Add one `-C link-arg=--export=<symbol>` line (one per line, sorted) to `program-test/.cargo/config.toml`, so the linker keeps it.
3. Add `program-test/src/builtins/<name>.rs` with the program-side `run` plus the host-side `scenarios()` and `fuzz()`, and `pub mod <name>;` in `program-test/src/builtins/mod.rs`. Copy a builtin with the same kind of signature.
4. Add one line to the `builtins!` list in `program-test/src/registry.rs`, keeping it sorted (a test checks).
5. Run `make cu-bless` and commit the new `program-test/cu/<name>.txt`, then `make program-test`.
