#!/usr/bin/env bash
# The linker of the libcall probe (libcall-probe/.cargo/config.toml); run by
# `cargo xtask libcall-probe`, not by hand.
#
# Runs sbpf-linker with the arguments rustc gives it, but emits assembly instead
# of an object, writes it where rustc expects the .so (so cargo copies it to
# libcall-probe/target/bpfel-unknown-none/release/liblibcall_probe.so), and dumps
# the final IR module to libcall-probe/target/probe-ir/post-opt.ll. No crate in
# the probe defines the codegen libcalls, so a real link would stop at the first
# `Symbol X is missing`; the assembly keeps every `call X` instead.
#
# sbpf-linker emits the assembly, then fails trying to read it back as an object
# ("Unknown file magic"). That one error is expected; any other error (an LLVM
# error, e.g. "unsupported signed division", which --fatal-errors false lets the
# linker get past) fails the link, so every probe must compile.
set -uo pipefail

out=
args=()
prev=
for a in "$@"; do
  if [ "$prev" = -o ]; then out=$a; fi
  case $a in
    # For opt-level s/z (CARGO_PROFILE_RELEASE_OPT_LEVEL) rustc passes -Os/-Oz,
    # which LLVM rejects ("use O2 with the optsize attribute"); rustc sets the
    # attribute.
    -Os | -Oz) a=-O2 ;;
  esac
  args+=("$a")
  prev=$a
done
[ -n "$out" ] || { echo "libcall-probe-link.sh: no -o in the arguments" >&2; exit 1; }

ir="$(cd "$(dirname "$0")/.." && pwd)/libcall-probe/target/probe-ir"
rm -rf "$ir" "$out"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
sbpf-linker "${args[@]}" --emit asm --fatal-errors false --dump-module "$ir" 2> "$log"
status=$?
expected='Error opening object file. Error detail: (Unknown file magic)'
# Its note that solana-compiler-builtins was not linked is expected too (see above).
not_linked='`solana-compiler-builtins` was not linked'
grep -vF -e "$expected" -e "$not_linked" "$log" >&2
if [ "$status" -ne 0 ]; then
  others=$(grep -i 'error' "$log" | grep -v "$expected")
  if [ -n "$others" ] || [ ! -s "$out" ] || [ ! -s "$ir/post-opt.ll" ]; then
    echo "libcall-probe-link.sh: sbpf-linker failed (exit $status)" >&2
    # cargo keeps the last good assembly; without the IR, xtask cannot pass on it.
    rm -rf "$ir"
    exit 1
  fi
fi
