#!/usr/bin/env bash
# Usage: scripts/proved-check.sh <base-ref>
#
# Exits 1 if a theorem listed in lean/proved.txt at <base-ref> is no longer
# listed in the working tree. lean-check.sh only enforces the rules for the
# theorems that are listed, so deleting a line would let its proof regress to
# `sorry` with CI green. Theorems are compared by name, so moving one to
# another module is fine. New entries do not count. The `proved-removal-ok` PR
# label overrides the failure.
set -euo pipefail

if [ $# -ne 1 ]; then
    echo "usage: $0 <base-ref>" >&2
    exit 2
fi
base=$1
file=lean/proved.txt

cd "$(git rev-parse --show-toplevel)"
git rev-parse --verify --quiet "$base^{commit}" >/dev/null || {
    echo "unknown base ref: $base" >&2
    exit 2
}

# Theorem names (second field), comments and blank lines dropped.
names() { sed 's/#.*//' | awk 'NF >= 2 { print $2 }' | sort -u; }

if ! git cat-file -e "$base:$file" 2>/dev/null; then
    echo "no $file at $base; nothing to compare"
    exit 0
fi
[ -f "$file" ] || { echo "$file is missing" >&2; exit 1; }

missing=$(comm -23 <(git show "$base:$file" | names) <(names < "$file"))
if [ -n "$missing" ]; then
    echo "$file: theorems listed at $base but not here:"
    echo "$missing" | sed 's/^/  /'
    echo "proved theorems removed against $base (add the proved-removal-ok label if intended)" >&2
    exit 1
fi
echo "no proved theorems removed against $base"
