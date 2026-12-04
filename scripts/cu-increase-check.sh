#!/usr/bin/env bash
# Usage: scripts/cu-increase-check.sh <base-ref>
#
# Compares program-test/cu/*.txt in the working tree with the same files at
# <base-ref> and exits 1 if any baseline got worse:
# - a scenario's CU rose;
# - a scenario present at <base-ref> is missing here (renamed or deleted);
# - a baseline file present at <base-ref> is missing here (all its scenarios
#   are listed).
# Otherwise renaming or deleting a scenario would hide an increase. New
# scenarios and new files do not count. The `cu-regression-ok` PR label
# overrides every failure.
set -euo pipefail

if [ $# -ne 1 ]; then
    echo "usage: $0 <base-ref>" >&2
    exit 2
fi
base=$1
dir=program-test/cu

cd "$(git rev-parse --show-toplevel)"
git rev-parse --verify --quiet "$base^{commit}" >/dev/null || {
    echo "unknown base ref: $base" >&2
    exit 2
}

status=0
# Baseline files at the base; a file that is new in this tree is not listed.
while IFS= read -r path; do
    [ -n "$path" ] || continue
    if [ ! -f "$path" ]; then
        echo "$path: baseline file removed; its scenarios were:"
        git show "$base:$path" | awk 'NF { printf "  %s %s\n", $1, $2 }'
        status=1
        continue
    fi
    out=$(
        awk -v file="$path" '
            NR == FNR { if (NF) old[$1] = $2; next }
            NF { seen[$1] = 1 }
            NF && ($1 in old) && $2 + 0 > old[$1] + 0 {
                printf "%s: %s %d -> %d (+%d)\n", file, $1, old[$1], $2, $2 - old[$1]
            }
            END {
                for (n in old) if (!(n in seen)) printf "%s: %s %d -> missing (renamed or removed)\n", file, n, old[n]
            }
        ' <(git show "$base:$path") "$path" | sort
    )
    if [ -n "$out" ]; then
        echo "$out"
        status=1
    fi
done < <(git ls-tree -r --name-only "$base" -- "$dir/")

if [ "$status" -ne 0 ]; then
    echo "CU increased, or baselines disappeared, against $base (add the cu-regression-ok label if intended)" >&2
else
    echo "no CU increases or missing baselines against $base"
fi
exit "$status"
