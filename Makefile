NIGHTLY_TOOLCHAIN := nightly-2026-11-24

.PHONY: nightly-version format clippy program-test program-test-weak fingerprint fingerprint-check

nightly-version:
	@echo $(NIGHTLY_TOOLCHAIN)

format:
	@cargo +$(NIGHTLY_TOOLCHAIN) fmt --all -- --check

clippy:
	@cargo +$(NIGHTLY_TOOLCHAIN) clippy --all --all-features --all-targets -- -D warnings

program-test:
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked && cargo test --locked

program-test-weak:
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked --features solana-compiler-builtins/weak-linkage

PROGRAM_SO := program-test/target/bpfel-unknown-none/release/libprogram_test.so
FINGERPRINT := program-test/fingerprint.txt

fingerprint:
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@scripts/fingerprint.sh $(PROGRAM_SO) > $(FINGERPRINT).tmp && mv $(FINGERPRINT).tmp $(FINGERPRINT)
	@cat $(FINGERPRINT)

fingerprint-check:
	@test -f $(FINGERPRINT) || { echo "no reference: run 'make fingerprint' on your base revision first" >&2; exit 1; }
	@cd program-test && cargo +$(NIGHTLY_TOOLCHAIN) build-bpf --locked
	@scripts/fingerprint.sh $(PROGRAM_SO) > $(FINGERPRINT).new
	@get() { grep "^$$1 " "$$2"; }; \
	if [ "$$(get sha256 $(FINGERPRINT))" = "$$(get sha256 $(FINGERPRINT).new)" ]; then \
		echo identical; rm -f $(FINGERPRINT).new; \
	elif [ "$$(get insns $(FINGERPRINT))" = "$$(get insns $(FINGERPRINT).new)" ] && [ "$$(get data $(FINGERPRINT))" = "$$(get data $(FINGERPRINT).new)" ]; then \
		echo "sha differs; same instruction multiset (NOT proof of equivalence — diff the disassembly)"; \
		echo "hint: diff <(llvm-objdump -d --no-show-raw-insn BASE.so) <(llvm-objdump -d --no-show-raw-insn $(PROGRAM_SO))  (keep a copy of the base .so)"; \
		rm -f $(FINGERPRINT).new; \
	else \
		echo "MISMATCH: instructions or data changed; compare $(FINGERPRINT) with $(FINGERPRINT).new" >&2; exit 1; \
	fi
