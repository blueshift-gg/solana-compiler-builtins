#!/usr/bin/env bash
# sbpf-linker, plus the program's assembly listing: use this script as the
# linker of a program that depends on solana-compiler-builtins to get, next to
# the .so rustc asks for, `<that .so>.s`, the same link emitted as assembly.
# The listing keeps every function's name (the .so has no symbol table), so
# `cargo xtask verify-so --asm <listing>` and `prove-so --asm <listing>` find
# each libcall by name instead of by likeness (CONTRIBUTING.md, "Verifying a
# program's libcalls"). They check the listing against the .so before use.
#
# In the program's .cargo/config.toml, in place of `-C linker=sbpf-linker`:
#
#   [target.bpfel-unknown-none]
#   linker = "/path/to/solana-compiler-builtins/scripts/sbpf-linker-asm.sh"
#
# The listing is written where rustc puts the linked .so, before cargo copies
# that to target/bpfel-unknown-none/release/: find it with
# `find target -name 'lib<name>.so.s'`. SBPF_LINKER names the linker binary
# (default sbpf-linker; tested with 0.2.8).
#
# For `opt-level = "s"`/`"z"` rustc passes -Os/-Oz, which sbpf-linker rejects
# (LLVM: "use O2 with the optsize attribute"); this script passes -O2, as rustc
# has already marked the functions optsize/minsize.
#
# sbpf-linker writes the listing, then fails trying to read it back as an
# object ("Unknown file magic"). That one error is expected; any other, or no
# listing, fails the link.
set -uo pipefail

linker=${SBPF_LINKER:-sbpf-linker}
out=
args=()
prev=
for a in "$@"; do
  if [ "$prev" = -o ]; then out=$a; fi
  case $a in
    -Os | -Oz) a=-O2 ;;
  esac
  args+=("$a")
  prev=$a
done
[ -n "$out" ] || { echo "sbpf-linker-asm.sh: no -o in the arguments" >&2; exit 1; }

"$linker" "${args[@]}" || exit $?

asm=()
prev=
for a in "${args[@]}"; do
  if [ "$prev" = -o ]; then a="$out.s"; fi
  asm+=("$a")
  prev=$a
done
rm -f "$out.s"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
"$linker" "${asm[@]}" --emit asm 2> "$log"
status=$?
expected='Error opening object file. Error detail: (Unknown file magic)'
grep -v "$expected" "$log" >&2
others=$(grep -i 'error' "$log" | grep -v "$expected")
if [ -n "$others" ] || [ ! -s "$out.s" ]; then
  echo "sbpf-linker-asm.sh: the listing link failed (exit $status)" >&2
  rm -f "$out.s"
  exit 1
fi
