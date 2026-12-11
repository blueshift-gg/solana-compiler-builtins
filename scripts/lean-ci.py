#!/usr/bin/env python3
"""Split the Lean build into CI jobs ("pieces") with a cache each (.github/workflows/ci.yml).

Pieces:
  shard1..shardN  the import closure of a set of root modules (the modules of the
                  Builtins and Ieee754 libraries that no other one imports, grouped
                  by builtin: SHARDS below), with each module's C object
  ieee            the ieee-check executable (IeeeCheck and its closure)
  spec            the spec-check executable (SpecCheck and its closure)
  final           everything `make lean` builds; its cache holds what no shard does
                  (the executables' root modules, the sbpf-lean objects, bin/)

Usage (from anywhere; paths are relative to the repository root):
  lean-ci.py key PIECE          cache key suffix: a hash of the toolchain, the Lake
                                config and manifest and the sources of the piece's
                                modules (all of them for `final`)
  lean-ci.py targets PIECE      the `lake build` targets of a shard or exe piece
  lean-ci.py pack PIECE TAR     tar the piece's outputs from lean/.lake into TAR
                                (to be extracted into lean/.lake)
  lean-ci.py shards              the number of shards
  lean-ci.py plan [LOG]         the shards, their roots and module counts; with a
                                `lake build` log (its "Built X (12s)" lines), each
                                shard's estimated cold time on a 4-vCPU runner
                                (its project modules; building sbpf-lean adds about half a minute)
  lean-ci.py balance LOG [N]    suggest SHARDS for N shards (default: as now) from
                                the module times of a cold `lake build` log

Lake decides staleness by hashes (sources, the imports' traces, the toolchain), not
mtimes, so outputs moved between jobs and checkouts are reused as they are; anything
missing or stale is rebuilt, so a stale or missing cache only costs time.
"""

import collections
import hashlib
import heapq
import os
import re
import subprocess
import sys

# Bump to invalidate every piece's cache (e.g. after changing what `pack` keeps).
VERSION = "1"

# Root groups per shard: `balance` on the log of a cold `lake build --wfail` (676
# modules, 1935 module-seconds on a 16-core M-series Mac, LEAN_NUM_THREADS=3). A group
# is the builtin a root module belongs to (`group` below). A root whose group is not
# listed goes to the last shard; `plan` reports it, and `balance` rebalances.
SHARDS = [
    ["Fixdfdi", "Fixunssfdi", "Floatunsisf", "Floatuntidf", "Fmaximum", "FmaximumNum",
     "Fminimum", "Fmodf", "Ltsf2", "Memcpy", "Memset", "Modti3"],
    ["Divti3", "Fixsfdi", "Fixunsdfti", "Floatdisf", "Floatsidf", "Floorf", "Lesf2",
     "RoundAway", "Roundf", "Sqrt", "Test", "Trunc", "Udivti3Worst", "Umodti3Worst"],
    ["Eqdf2", "Extendsfdf2", "Floatdidf", "Floattisf", "Floatundidf", "Fmaximumf",
     "Multi3", "Powisf2", "Rintf", "Subsf3", "Truncdfsf2", "Unorddf2"],
    ["Cbrtf", "Ceilf", "Example", "Fdimf", "Floattidf", "Floatundisf", "Floatunsidf",
     "Fminimumf", "Ieee754", "Ledf2", "Nesf2", "Rint", "Sqrtf", "Truncf", "Unordsf2"],
    ["Ceil", "Fdim", "Fixdfti", "Fixsfti", "Fixunssfti", "Floor", "FminimumNumf", "Fmod",
     "Gedf2", "Gtsf2", "Ltdf2", "Negdf2", "Powidf2", "Subdf3"],
    ["Bcmp", "Builtins", "Cbrt", "Eqsf2", "Fixunsdfdi", "Floatsisf", "Floatuntisf",
     "Fma", "Fmaf", "FmaximumNumf", "FminimumNum", "Gesf2", "Gtdf2", "Memcmp", "Memmove",
     "Nedf2"],
]

# Executable pieces: piece -> (executable, root module).
EXES = {"ieee": ("ieee-check", "IeeeCheck"), "spec": ("spec-check", "SpecCheck")}

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = os.path.join(ROOT, "lean")
LAKE = os.path.join(LEAN, ".lake")
CONFIG = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
LIBS = ("Builtins", "Ieee754")
SCRIPTS = ("CheckAxioms.lean", "ProveSoDeps.lean")


def die(msg):
    sys.exit(f"lean-ci: {msg}")


def strip_comments(src):
    # Block comments nest; line comments run to the end of the line.
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and src.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            i += 1
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def load():
    """Module -> (source path, imports within the project)."""
    mods = {}
    for dirpath, dirnames, files in os.walk(LEAN):
        rel = os.path.relpath(dirpath, LEAN)
        if rel == ".":
            dirnames[:] = [d for d in dirnames if d not in (".lake", "ProveSo")]
        for f in files:
            # Scripts `make lean` runs with `lake env lean`; Lake builds no .olean for them.
            if not f.endswith(".lean") or (rel == "." and f in SCRIPTS):
                continue
            path = os.path.normpath(os.path.join(rel, f))
            mods[path[:-5].replace(os.sep, ".")] = path
    graph = {}
    for m, path in mods.items():
        with open(os.path.join(LEAN, path), encoding="utf-8") as fh:
            src = strip_comments(fh.read())
        imps = re.findall(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", src, re.M)
        graph[m] = (path, sorted({i for i in imps if i in mods}))
    return graph


def exe_roots():
    with open(os.path.join(LEAN, "lakefile.toml"), encoding="utf-8") as fh:
        return re.findall(r'^\s*root\s*=\s*"([^"]+)"', fh.read(), re.M)


def closure(graph, roots):
    seen, stack = set(), list(roots)
    while stack:
        m = stack.pop()
        if m not in seen:
            seen.add(m)
            stack.extend(graph[m][1])
    return seen


def lib_modules(graph):
    return [m for m in graph if m == "Builtins" or m.split(".")[0] in LIBS and "." in m]


def roots_of(graph):
    """The library modules no other library module imports."""
    libs = lib_modules(graph)
    imported = {i for m in libs for i in graph[m][1]}
    return sorted(m for m in libs if m not in imported)


def group(m):
    p = m.split(".")
    if p[0] == "Ieee754" or len(p) == 1:
        return p[0]
    if p[1] in ("Float", "Mem") and len(p) > 2:
        return p[2]
    return p[1]


def shard_roots(graph, shards=SHARDS):
    """Shard index -> its root modules; also the groups no shard lists."""
    where = {g: i for i, gs in enumerate(shards) for g in gs}
    out, unlisted = [[] for _ in shards], set()
    for r in roots_of(graph):
        i = where.get(group(r))
        if i is None:
            unlisted.add(group(r))
            i = len(shards) - 1
        out[i].append(r)
    return out, sorted(unlisted)


def piece_modules(graph, piece):
    if piece == "final":
        return set(graph)
    if piece in EXES:
        return closure(graph, [EXES[piece][1]])
    m = re.fullmatch(r"shard([1-9][0-9]*)", piece)
    if not m or int(m.group(1)) > len(SHARDS):
        die(f"unknown piece {piece!r} (shard1..shard{len(SHARDS)}, {', '.join(EXES)}, final)")
    return closure(graph, shard_roots(graph)[0][int(m.group(1)) - 1])


def key(graph, piece):
    h = hashlib.sha256(f"lean-ci {VERSION} {piece}\0".encode())
    for f in CONFIG:
        with open(os.path.join(LEAN, f), "rb") as fh:
            h.update(f.encode() + b"\0" + fh.read() + b"\0")
    for m in sorted(piece_modules(graph, piece)):
        with open(os.path.join(LEAN, graph[m][0]), "rb") as fh:
            h.update(m.encode() + b"\0" + fh.read() + b"\0")
    return h.hexdigest()


def targets(graph, piece):
    if piece in EXES:
        return [EXES[piece][0]]
    if piece == "final":
        die("final builds with `make lean`")
    # Each module's C object too (and so its .olean): the final job links the
    # executables from them.
    return [f"+{m}:c.o" for m in sorted(piece_modules(graph, piece))]


def outputs(m):
    """Lake's outputs of module m, relative to lean/.lake (olean, ilean, traces, C, object)."""
    p = m.replace(".", "/")
    files = []
    for d in ("build/lib/lean", "build/ir"):
        base = os.path.join(LAKE, d, os.path.dirname(p))
        stem = os.path.basename(p) + "."
        if os.path.isdir(base):
            files += [os.path.join(d, os.path.dirname(p), f) for f in os.listdir(base)
                      if f.startswith(stem) and os.path.isfile(os.path.join(base, f))]
    return files


def pack(graph, piece, tar):
    if piece == "final":
        # What no shard holds: the executables' root modules and bin/. The shards'
        # caches hold the rest.
        sharded = set().union(*(piece_modules(graph, f"shard{i + 1}") for i in range(len(SHARDS))))
        mods = set(graph) - sharded
        bins = ["build/bin"] if os.path.isdir(os.path.join(LAKE, "build/bin")) else []
    else:
        mods = piece_modules(graph, piece)
        bins = []
        if piece in EXES:
            exe = EXES[piece][0]
            bins = [os.path.join("build/bin", f) for f in os.listdir(os.path.join(LAKE, "build/bin"))
                    if f == exe or f.startswith(exe + ".")]
    files = sorted(f for m in mods for f in outputs(m))
    missing = [m for m in mods if not any(f.endswith(".olean") for f in outputs(m))]
    if missing:
        die(f"{piece}: no .olean for {len(missing)} module(s), e.g. {sorted(missing)[0]}")
    # The sbpf-lean checkout and its build (Sbpf.*): every piece needs them, and
    # Lake reuses a checkout at the manifest's revision.
    entries = ["packages"] + bins + files
    os.makedirs(os.path.dirname(os.path.abspath(tar)), exist_ok=True)
    listing = tar + ".list"
    with open(listing, "w") as fh:
        fh.write("\n".join(entries) + "\n")
    subprocess.run(["tar", "-cf", tar, "-C", LAKE, "-T", listing], check=True)
    os.remove(listing)
    print(f"lean-ci: {piece}: {len(mods)} modules, {len(files)} files, "
          f"{os.path.getsize(tar) / 2**20:.0f} MiB -> {tar}")


def times_of(log):
    t = {}
    pat = re.compile(r"\] Built ([^\s:]+) \(([\d.]+)(ms|s)\)")
    with open(log, encoding="utf-8", errors="replace") as fh:
        for line in fh:
            m = pat.search(line)
            if m:
                t[m.group(1)] = float(m.group(2)) / (1000 if m.group(3) == "ms" else 1)
    return t


# How many times slower a 4-vCPU GitHub runner, building four modules at once,
# builds a module than the machine of the log `plan` and `balance` read. Fitted on
# the CI log of a 519-module rebuild (19 min) against a cold build on a 16-core
# M-series Mac with LEAN_NUM_THREADS=3: this schedule then gives the same 19 min.
SLOWDOWN = 2.5


def makespan(graph, mods, t, slots=4):
    """List-schedule mods (deps outside mods are built) on `slots` workers, longest path first."""
    succ, indeg = collections.defaultdict(list), {}
    for m in mods:
        ds = [d for d in graph[m][1] if d in mods]
        indeg[m] = len(ds)
        for d in ds:
            succ[d].append(m)
    memo = {}

    def tail(m):
        if m not in memo:
            memo[m] = t.get(m, 0.0) + max((tail(s) for s in succ[m]), default=0.0)
        return memo[m]

    sys.setrecursionlimit(10000)
    ready = [(-tail(m), m) for m in mods if indeg[m] == 0]
    heapq.heapify(ready)
    running, now, free = [], 0.0, slots
    while ready or running:
        while ready and free:
            _, m = heapq.heappop(ready)
            heapq.heappush(running, (now + t.get(m, 0.0), m))
            free -= 1
        now, m = heapq.heappop(running)
        free += 1
        for s in succ[m]:
            indeg[s] -= 1
            if indeg[s] == 0:
                heapq.heappush(ready, (-tail(s), s))
    return now * SLOWDOWN


def plan(graph, log=None):
    t = times_of(log) if log else None
    roots, unlisted = shard_roots(graph)
    for i, rs in enumerate(roots):
        mods = closure(graph, rs)
        est = f", ~{makespan(graph, mods, t) / 60:.1f} min cold" if t else ""
        print(f"shard{i + 1}: {len(rs)} roots, {len(mods)} modules{est}")
        print("  " + " ".join(rs))
    for p in EXES:
        mods = piece_modules(graph, p)
        est = f", ~{makespan(graph, mods, t) / 60:.1f} min cold" if t else ""
        print(f"{p}: {len(mods)} modules{est}")
    if unlisted:
        print(f"groups in no shard (built in shard{len(SHARDS)}): {' '.join(unlisted)}")


def balance(graph, log, n):
    t = times_of(log)
    groups = collections.defaultdict(list)
    for r in roots_of(graph):
        groups[group(r)].append(r)
    cl = {g: closure(graph, rs) for g, rs in groups.items()}
    work = lambda mods: sum(t.get(m, 0.0) for m in mods)
    # Largest group first, each to the shard whose total work (closures overlap, so
    # counted once) it raises least.
    order = sorted(groups, key=lambda g: (-work(cl[g]), g))
    shards = [(set(), []) for _ in range(n)]
    for g in order:
        best = min(range(n), key=lambda i: (work(shards[i][0] | cl[g]), i))
        shards[best][0].update(cl[g])
        shards[best][1].append(g)
    for i, (mods, gs) in enumerate(shards):
        print(f"# shard{i + 1}: ~{makespan(graph, mods, t) / 60:.1f} min cold, {len(mods)} modules")
        print(f"    {sorted(gs)!r},")


def main(argv):
    if len(argv) < 2:
        die(__doc__)
    cmd, args = argv[1], argv[2:]
    graph = load()
    missing = [r for r in exe_roots() if r not in graph]
    if missing:
        die(f"executable roots not found: {missing}")
    if cmd == "key" and len(args) == 1:
        print(key(graph, args[0]))
    elif cmd == "targets" and len(args) == 1:
        print(" ".join(targets(graph, args[0])))
    elif cmd == "pack" and len(args) == 2:
        pack(graph, args[0], args[1])
    elif cmd == "shards" and not args:
        print(len(SHARDS))
    elif cmd == "plan" and len(args) <= 1:
        plan(graph, *args)
    elif cmd == "balance" and 1 <= len(args) <= 2:
        balance(graph, args[0], int(args[1]) if len(args) == 2 else len(SHARDS))
    else:
        die(__doc__)


if __name__ == "__main__":
    main(sys.argv)
