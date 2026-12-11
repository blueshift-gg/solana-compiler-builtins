NIGHTLY_TOOLCHAIN := nightly-2026-11-24

.PHONY: nightly-version format clippy program-test cu-bless fuzz float-model cu-diff cu-check proved-check spec-diff specs libcall-check libcall-probe xtask-test program-test-weak fingerprint fingerprint-check lean difftest extract extract-verify cu-bounds proof-aid verify-so prove-so verify-so-fixture

nightly-version:
	@echo $(NIGHTLY_TOOLCHAIN)

# The CU baselines and lean/Builtins/Generated were produced with this
# sbpf-linker; another version can change the bytes and every CU. Targets that
# build the harness check `sbpf-linker --version` first: a mismatch fails the
# targets that write committed files (cu-bless, extract, fingerprint) and, when
# CI is set (GitHub Actions sets CI=true), every target; otherwise it warns.
SBPF_LINKER_VERSION := 0.2.8
# $(call check_linker,fail|warn)
define check_linker
	@v=$$(sbpf-linker --version 2>/dev/null | head -n1 | awk '{print $$2}'); \
	if [ "$$v" != "$(SBPF_LINKER_VERSION)" ]; then \
		msg="sbpf-linker $${v:-not found}, expected $(SBPF_LINKER_VERSION) (the release binary at https://github.com/blueshift-gg/sbpf-linker/releases/tag/v$(SBPF_LINKER_VERSION))"; \
		if [ "$(1)" = fail ] || [ -n "$$CI" ]; then echo "error: $$msg" >&2; exit 1; fi; \
		echo "warning: $$msg; bytes and CUs may differ from the committed ones" >&2; \
	fi
endef

format:
	@cargo +$(NIGHTLY_TOOLCHAIN) fmt --all -- --check
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) fmt -- --check
	@cd xtask && cargo +$(NIGHTLY_TOOLCHAIN) fmt -- --check
	@cd libcall-probe && cargo +$(NIGHTLY_TOOLCHAIN) fmt -- --check
	@cd verify-so-fixture && cargo +$(NIGHTLY_TOOLCHAIN) fmt -- --check

clippy:
	@cargo +$(NIGHTLY_TOOLCHAIN) clippy --all --all-features --all-targets -- -D warnings
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) clippy --locked --all-targets -- -D warnings
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) clippy --locked --release --target bpfel-unknown-none -Z build-std=core,alloc -- -D warnings
	@cd xtask && cargo +$(NIGHTLY_TOOLCHAIN) clippy --locked --all-targets -- -D warnings

# Differential fuzz iterations per builtin in `make program-test` (and CI).
FUZZ_ITERS ?= 4096

# Everything but the fuzzer in debug, then the fuzzer in release (it is
# dominated by Mollusk, which is far faster optimized).
program-test:
	$(call check_linker,warn)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked && cargo test --locked -- --skip fuzz_all && FUZZ_ITERS=$(FUZZ_ITERS) cargo test --locked --release --test fuzz

# Rewrite program-test/cu/*.txt with the CUs measured now.
cu-bless:
	$(call check_linker,fail)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked && CU_BLESS=1 cargo test --locked --test cu

# Long differential fuzz run (CI runs $(FUZZ_ITERS) per builtin via program-test).
fuzz:
	$(call check_linker,warn)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked && FUZZ_ITERS=$${FUZZ_ITERS:-20000} cargo test --locked --release --test fuzz

# Host model sweep of the float builtins (program-test/tests/float_model.rs):
# every exponent (pair) with sampled significands plus FLOAT_MODEL_DRAWS (default 10^8) draws
# per builtin against the host's native operations. The default test run
# (make program-test, CI) does a 2^20-draw slice.
float-model:
	@cd program-test && cargo test --locked --release --test float_model -- --ignored --nocapture

# Per-scenario CU of the working tree against BASE: make cu-diff BASE=<ref> [NAMES="divdf3 muldf3"]
cu-diff:
	@test -n "$(BASE)" || { echo "usage: make cu-diff BASE=<ref> [NAMES=\"name ...\"]" >&2; exit 2; }
	@cargo xtask cu-diff $(BASE) $(NAMES)

# The CU gate's check: fail if a baseline got worse against BASE (make cu-check BASE=<ref>).
cu-check:
	@test -n "$(BASE)" || { echo "usage: make cu-check BASE=<ref>" >&2; exit 2; }
	@cargo xtask cu-check $(BASE)

# The CU gate's proved.txt check: fail if a theorem listed at BASE is gone (make proved-check BASE=<ref>).
proved-check:
	@test -n "$(BASE)" || { echo "usage: make proved-check BASE=<ref>" >&2; exit 2; }
	@cargo xtask proved-check $(BASE)

# The CU gate's spec check: fail if a spec in lean/specs.txt changed or is gone against BASE,
# except a lower constant cuBound (make spec-diff BASE=<ref>); see xtask/src/specs.rs.
spec-diff:
	@test -n "$(BASE)" || { echo "usage: make spec-diff BASE=<ref>" >&2; exit 2; }
	@cargo xtask spec-diff $(BASE)

# Regenerate lean/specs.txt, the fingerprint of every builtin's spec (lean/SpecPrint.lean),
# from the built proofs. Commit the result: CI regenerates it and fails on any difference.
specs:
	@cd lean && lake build cu-bound spec-print && lake exe spec-print > specs.txt.tmp && mv specs.txt.tmp specs.txt

# Every libcall src/ exports is a registered builtin with a Verified (harness bound) and
# a Correct (build-independent) theorem at its extracted entry (lean/CuBound.lean), both
# listed in lean/proved.txt (an unlisted one is a pending spec: an error only with
# LEAN_REQUIRE_PROVED); see xtask/src/libcalls.rs.
libcall-check:
	@cargo xtask libcall-check

# Build the probe crate (libcall-probe/: every primitive integer, float and memory
# operation) with the canonical toolchain and fail unless the libcalls it calls are
# exactly the entries of docs/libcalls.md; see xtask/src/libcall_probe.rs.
libcall-probe:
	$(call check_linker,warn)
	@cd libcall-probe && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@cargo xtask libcall-probe

# xtask's unit tests (stable Rust, like `cargo xtask`).
xtask-test:
	@cd xtask && cargo test --locked --release

program-test-weak:
	$(call check_linker,warn)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked --features solana-compiler-builtins/weak-linkage

# Whether each libcall in an sBPF v3 program is the proved bytecode
# (lean/Builtins/Generated): proved, absent, or DIFFERENT (fails); see
# xtask/src/verify_so.rs. make verify-so SO=<program.so> [ASM=<program.so.s>] [ARGS=--all]
# ASM, the linker's listing (scripts/sbpf-linker-asm.sh), makes it exact.
verify-so:
	@test -n "$(SO)" || { echo "usage: make verify-so SO=<program.so> [ASM=<program.so.s>] [ARGS=--all]" >&2; exit 2; }
	@cd xtask && cargo run --locked --release -q -- verify-so $(if $(ASM),--asm $(abspath $(ASM))) $(ARGS) $(abspath $(SO))

# Prove a program's own copies of the libcalls that differ from the proved bodies
# (Correct <program> <slot> <name>Sem), writing lean/ProveSo/<NAME>/ and building
# each proof with Lake; see xtask/src/prove_so.rs and CONTRIBUTING.md, "Verifying a
# program's libcalls". make prove-so SO=<program.so> [ASM=<program.so.s>] [ARGS="--name N --only memset,..."]
prove-so:
	@test -n "$(SO)" || { echo "usage: make prove-so SO=<program.so> [ASM=<program.so.s>] [ARGS=...]" >&2; exit 2; }
	@cd xtask && cargo run --locked --release -q -- prove-so $(if $(ASM),--asm $(abspath $(ASM))) $(ARGS) $(abspath $(SO))

# The listing linker (scripts/sbpf-linker-asm.sh) and the exact checks, end to end:
# build verify-so-fixture/ at the harness's flags and require `verify-so --asm` to
# pass (its three libcalls are the proved bytes); build it with weak-linkage, whose
# libcalls are upstream compiler_builtins' under fat LTO (README, "Overriding a
# builtin"), and require `verify-so --asm` to fail on them (exit 1) and `prove-so
# --asm` to find the three copies (and the first build's as the proved code); and
# require a listing of one build to be rejected for the other's .so (exit 2).
FIXTURE_DIR := verify-so-fixture/target
# $(call fixture_build,<name>,<cargo flags>): a build in its own target dir (so its
# listing is the only one there), its .so and listing kept as <name>.so{,.s}.
fixture_build = cd verify-so-fixture && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked --target-dir target/$(1) $(2) \
	&& cp target/$(1)/bpfel-unknown-none/release/libverify_so_fixture.so target/$(1).so \
	&& cp "$$(find target/$(1) -name 'libverify_so_fixture.so.s')" target/$(1).so.s
XTASK_RUN := cd xtask && cargo run --locked --release -q --
verify-so-fixture:
	$(call check_linker,warn)
	@$(call fixture_build,strong,)
	@$(call fixture_build,weak,--features weak-linkage)
	@$(XTASK_RUN) verify-so --asm $(abspath $(FIXTURE_DIR))/strong.so.s $(abspath $(FIXTURE_DIR))/strong.so
	@$(XTASK_RUN) verify-so --asm $(abspath $(FIXTURE_DIR))/weak.so.s $(abspath $(FIXTURE_DIR))/weak.so; \
		test $$? -eq 1 || { echo "verify-so --asm must fail on the weak-linkage build's upstream libcalls" >&2; exit 1; }
	@$(XTASK_RUN) prove-so --asm $(abspath $(FIXTURE_DIR))/weak.so.s --no-lake --name FixtureWeak $(abspath $(FIXTURE_DIR))/weak.so \
		| tee $(abspath $(FIXTURE_DIR))/prove-so.txt; grep -q ': 3 libcall copies differ' $(abspath $(FIXTURE_DIR))/prove-so.txt \
		|| { echo "prove-so --asm must find the weak-linkage build's three copies" >&2; exit 1; }
	@$(XTASK_RUN) prove-so --asm $(abspath $(FIXTURE_DIR))/strong.so.s --no-lake --name FixtureStrong $(abspath $(FIXTURE_DIR))/strong.so \
		| tee $(abspath $(FIXTURE_DIR))/prove-so-strong.txt; grep -q ': 0 libcall copies differ from the proved bodies, 3 are the proved code' $(abspath $(FIXTURE_DIR))/prove-so-strong.txt \
		|| { echo "prove-so --asm must find the harness-profile build's three copies of the proved code" >&2; exit 1; }
	@$(XTASK_RUN) verify-so --asm $(abspath $(FIXTURE_DIR))/strong.so.s $(abspath $(FIXTURE_DIR))/weak.so; \
		test $$? -eq 2 || { echo "verify-so --asm must reject another build's listing" >&2; exit 1; }
	@echo "verify-so-fixture: ok"

PROGRAM_SO := program-test/target/bpfel-unknown-none/release/libprogram_test.so
FINGERPRINT := program-test/fingerprint.txt

fingerprint:
	$(call check_linker,fail)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@scripts/fingerprint.sh $(PROGRAM_SO) > $(FINGERPRINT).tmp && mv $(FINGERPRINT).tmp $(FINGERPRINT)
	@cat $(FINGERPRINT)

fingerprint-check:
	$(call check_linker,warn)
	@test -f $(FINGERPRINT) || { echo "no reference: run 'make fingerprint' on your base revision first" >&2; exit 1; }
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@scripts/fingerprint.sh $(PROGRAM_SO) > $(FINGERPRINT).new
	@get() { grep "^$$1 " "$$2"; }; \
	if [ "$$(get sha256 $(FINGERPRINT))" = "$$(get sha256 $(FINGERPRINT).new)" ]; then \
		echo identical; rm -f $(FINGERPRINT).new; \
	else \
		echo "MISMATCH: the .so is not byte-identical; compare $(FINGERPRINT) with $(FINGERPRINT).new" >&2; \
		if [ "$$(get insns $(FINGERPRINT))" = "$$(get insns $(FINGERPRINT).new)" ] && [ "$$(get data $(FINGERPRINT))" = "$$(get data $(FINGERPRINT).new)" ]; then \
			echo "note: same instruction multiset and non-code bytes, but branch and call targets are not compared, so control flow may differ" >&2; \
		fi; \
		echo "hint: diff <(llvm-objdump -d --no-show-raw-insn BASE.so) <(llvm-objdump -d --no-show-raw-insn $(PROGRAM_SO))  (keep a copy of the base .so)" >&2; \
		exit 1; \
	fi

# Build the Lean proofs and every Lean executable, failing on any warning (--wfail;
# lake replays an up-to-date module's warnings, so they fail every run), then enforce
# the no-sorry/axiom rules on lean/proved.txt. ProveSoDeps.lean (run by `xtask
# prove-so`, in no library) is elaborated too, so that it does not rot.
lean:
	@cd lean && lake build --wfail && lake build --wfail ieee-check spec-check cu-bound spec-print \
		&& lake env lean -DwarningAsError=true ProveSoDeps.lean && ../scripts/lean-check.sh

# Differential test of the Lean model (Sbpf, from the sbpf-lean dependency)
# against solana-sbpf 0.23.0: sbpf-lean's regression cases, the coverage sweep
# and DIFFTEST_CASES generated cases (failing if any (opcode, edge class) pair
# of sbpf-lean's conformance/src/coverage.rs is left uncovered), and every
# builtin scenario of the harness .so (see xtask/src/difftest.rs). On x86_64
# the JIT is compared too. `lake build sbpf-run` builds the model in the
# dependency's checkout (lean/.lake/packages/sbpf-lean/.lake/build/bin/sbpf-run);
# xtask finds it through lean/lake-manifest.json.
DIFFTEST_CASES ?= 10000
DIFFTEST_SEED ?= 1
# e.g. --require-jit (CI on x86_64)
DIFFTEST_FLAGS ?=

difftest:
	$(call check_linker,warn)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@cd lean && lake build sbpf-run
	@cd xtask && cargo run --locked --release -- difftest --regressions --cases $(DIFFTEST_CASES) --seed $(DIFFTEST_SEED) --builtins $(DIFFTEST_FLAGS)

# Regenerate lean/Builtins/Generated/{Program,Entries}.lean (the harness .so's text and
# each builtin's entry slot) from a fresh build; see xtask/src/extract.rs. Commit the
# result: CI rebuilds, regenerates and fails on any difference.
extract:
	$(call check_linker,fail)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@cd xtask && cargo run --locked --release -- extract

# Without writing: fail if lean/Builtins/Generated is stale, then run every
# non-fixed scenario of every builtin from its generated entry in the Lean model
# (sbpf-check) and the reference VM; both must agree and give the expected result.
extract-verify:
	$(call check_linker,warn)
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@cd lean && lake build sbpf-check
	@cd xtask && cargo run --locked --release -- extract --verify

# Each builtin's spec CU bound (lean/CuBound.lean) next to its CU on every
# non-fixed scenario and the program-test/cu baseline; fails if a CU exceeds
# its bound. Needs the proofs built (make lean). See scripts/cu-bounds.sh.
cu-bounds:
	@scripts/cu-bounds.sh

# Proof repair aids (lean/ProofAid.lean), e.g. make proof-aid ARGS="cfg divdf3 --diff HEAD";
# see CONTRIBUTING.md, "Repairing proofs after a bytecode change".
proof-aid:
	@cd xtask && cargo run --locked --release -q -- proof-aid $(ARGS)
