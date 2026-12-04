#!/usr/bin/env bash
# Usage: scripts/cu-diff.sh <base-ref> [name...]
#
# Prints, for each scenario of program-test/cu/<name>.txt, `name  base  head
# delta` comparing the working tree with <base-ref>, then the per-file sum and the sum over the scenarios present on both sides
# (`sum (common)`).
# `new` / `removed` mark a scenario present on one side only (a missing side
# counts as 0 in the sum). Without names, every baseline file on either side
# is compared. Works with bash 3.2 (macOS) and Linux.
set -euo pipefail

if [ $# -lt 1 ]; then
    echo "usage: $0 <base-ref> [name...]" >&2
    exit 2
fi
base=$1
shift
dir=program-test/cu

cd "$(git rev-parse --show-toplevel)"
git rev-parse --verify --quiet "$base^{commit}" >/dev/null || {
    echo "unknown base ref: $base" >&2
    exit 2
}

if [ $# -gt 0 ]; then
    names=("$@")
else
    # Union of the files at the base and in the tree.
    names=()
    while IFS= read -r n; do
        names+=("$n")
    done < <(
        {
            git ls-tree -r --name-only "$base" -- "$dir/"
            for f in "$dir"/*.txt; do [ -f "$f" ] && echo "$f"; done
        } | sed -e "s|^$dir/||" -e 's|\.txt$||' | sort -u
    )
fi

empty=$(mktemp)
trap 'rm -f "$empty"' EXIT

for name in "${names[@]}"; do
    path="$dir/$name.txt"
    if [ -f "$path" ]; then head_file=$path; else head_file=$empty; fi
    if ! base_text=$(git show "$base:$path" 2>/dev/null); then
        base_text=""
        if [ ! -f "$path" ]; then
            echo "no baseline file for $name at $base or in the tree" >&2
            exit 2
        fi
    fi
    out=$(
        awk '
            NR == FNR { if (NF) { old[$1] = $2; seen[$1] = 1 } next }
            NF { cur[$1] = $2; seen[$1] = 1 }
            END {
                for (n in seen) {
                    if (!(n in old)) { printf "%-28s %8s %8d %8s\n", n, "new", cur[n], "new"; sh += cur[n] }
                    else if (!(n in cur)) { printf "%-28s %8d %8s %8s\n", n, old[n], "removed", "removed"; sb += old[n] }
                    else { printf "%-28s %8d %8d %+8d\n", n, old[n], cur[n], cur[n] - old[n]; sb += old[n]; sh += cur[n]; cb += old[n]; ch += cur[n] }
                }
                printf "~sum %8d %8d %+8d\n", sb, sh, sh - sb
                printf "~csum %8d %8d %+8d\n", cb, ch, ch - cb
            }
        ' <(printf '%s\n' "$base_text") "$head_file"
    )
    echo "== $name"
    echo "$out" | grep -v '^~c\?sum ' | LC_ALL=C sort
    echo "$out" | grep '^~sum ' | sed 's/^~sum /sum                         /'
    echo "$out" | grep '^~csum ' | sed 's/^~csum /sum (common)                /'
done
