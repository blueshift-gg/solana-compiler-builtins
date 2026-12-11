#!/usr/bin/env bash
# Every builtin's spec CU bound next to what it costs; fails if a cost exceeds
# its bound. `make cu-bounds` runs it; CI runs it in the Lean job.
#
# For each non-fixed scenario of each builtin (program-test), `xtask cu-bounds`
# calls the builtin at its entry with the scenario's inputs in `cu-bound`
# (lean/CuBound.lean: sbpf-check plus each spec's `cuBound`, evaluated at that
# call-entry state, so input-dependent bounds such as memset's are evaluated
# per scenario). It prints, per builtin:
#   bound       the spec's cuBound (a range when it depends on the inputs)
#   max direct  the most CU the call itself used: the builtin's body including
#               its exit, which is what cuBound counts (equal to solana-sbpf's
#               count on the same call, as `make extract-verify` checks)
#   max window  the most of the committed program-test/cu baseline, which is the
#               timed window: the call plus the harness glue around it
#   glue        window - direct per scenario (the wrapper's loads, the call
#               instruction, stores; constant per wrapper path)
#   min slack   the least bound - direct
# and, for input-dependent bounds, every scenario. It also fails if a builtin
# has no scenario left to check, so that none passes vacuously. "proved" means lean/proved.txt
# lists <name>_verified; "spec only" marks a spec whose proof is pending (allowed on
# branches only, CONTRIBUTING.md "Proofs that lag"). `lake exe spec-check` checks every
# spec's bound against the bytecode independently of the proofs.
#
# Needs the Lean proofs built (`make lean`; cu-bound imports the spec files) and
# a stable Rust toolchain for xtask. Extra arguments go to `xtask cu-bounds`.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
log=$(mktemp)
trap 'rm -f "$log"' EXIT
(cd "$root/lean" && lake build cu-bound) > "$log" 2>&1 || {
  cat "$log" >&2; echo "cu-bounds: building lean/CuBound.lean failed" >&2; exit 1; }
cd "$root/xtask" && cargo run --locked --release --quiet -- cu-bounds "$@"
