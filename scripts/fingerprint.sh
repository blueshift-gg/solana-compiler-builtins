#!/usr/bin/env bash
# Usage: scripts/fingerprint.sh <so-path>
# Prints:
#   sha256 <hex>   sha256 of the .so itself
#   insns <hex>    sha256 of the normalized, sorted instruction listing
#   data <hex>     sha256 of the file with the executable PT_LOAD range removed
#                  (headers, read-only segment, everything objdump -d skips)
# The normalized listing drops addresses, replaces goto/call targets and <...>
# annotations with X, and sorts lines. Equal insns+data means the same
# multiset of instructions and the same non-code bytes; it does NOT prove the
# programs are equivalent (control flow and call targets are erased), so
# `make fingerprint-check` fails whenever the sha256 differs and only reports
# insns/data as a diagnostic. Diff the unsorted disassemblies to review it.
set -euo pipefail

so="${1:?usage: fingerprint.sh <so-path>}"

if command -v llvm-objdump >/dev/null 2>&1; then
  objdump=llvm-objdump
elif [ -x /opt/homebrew/opt/llvm/bin/llvm-objdump ]; then
  objdump=/opt/homebrew/opt/llvm/bin/llvm-objdump
else
  echo "llvm-objdump not found" >&2
  exit 1
fi

if command -v llvm-readelf >/dev/null 2>&1; then
  readelf=llvm-readelf
elif [ -x /opt/homebrew/opt/llvm/bin/llvm-readelf ]; then
  readelf=/opt/homebrew/opt/llvm/bin/llvm-readelf
else
  echo "llvm-readelf not found" >&2
  exit 1
fi

if command -v sha256sum >/dev/null 2>&1; then
  sha() { sha256sum | cut -d' ' -f1; }
else
  sha() { shasum -a 256 | cut -d' ' -f1; }
fi

echo "sha256 $(sha < "$so")"

insns=$("$objdump" -d --no-show-raw-insn "$so" \
  | sed -E \
      -e '1,/^Disassembly of section/d' \
      -e 's/^[[:space:]]*[0-9a-fA-F]+:[[:space:]]*//' \
      -e 's/^[0-9a-fA-F]+ </</' \
      -e 's/(goto|call) [-+]?(0x)?[0-9a-fA-F]+/\1 X/' \
      -e 's/<[^>]*>/X/g' \
  | LC_ALL=C sort | sha)
echo "insns $insns"

# Executable PT_LOAD file range (offset, size), from the program headers.
read -r xoff xsize < <("$readelf" -l -W "$so" \
  | awk '$1 == "LOAD" { f = ""; for (i = 7; i <= NF; i++) if ($i !~ /^0x/) f = f $i
                         if (f ~ /E/) { print $2, $5; exit } }')
if [ -z "${xoff:-}" ]; then
  echo "no executable PT_LOAD found in $so" >&2
  exit 1
fi
xoff=$((xoff))
xsize=$((xsize))
data=$({ head -c "$xoff" "$so"; tail -c +"$((xoff + xsize + 1))" "$so"; } | sha)
echo "data $data"
