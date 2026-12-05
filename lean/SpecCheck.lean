import Std.Data.HashMap
import Ieee754.Gen
import Builtins.Float.Adddf3
import Builtins.Float.Subdf3
import Builtins.Float.Muldf3
import Builtins.Float.Divdf3
import Builtins.Float.Floatundidf
import Builtins.Float.Fixunsdfdi
import Builtins.Float.Gedf2
import Builtins.Float.Gtdf2

/-!
# `lake exe spec-check`: the float builtins' bytecode against their specs

A test of the float specs (`Builtins/Float/*.lean`), not a proof. For each of the
eight float builtins it checks two things.

1. **The CU bound is reached and within the longest path.** The CFG from the entry (in
   `Builtins.Generated.program`) is walked, and a loop is an error. The longest path
   to the function's own `exit` is computed in executed instructions: 1 CU each
   (`step` charges one per instruction, `lddw` included), with an internal `call`
   costing the callee's longest path. A syscall or a `callx` is an error.
   `spec.cuBound` must be at most that, and some input (below) must use exactly
   `spec.cuBound` CUs, so the check fails if the bytecode changes either way. The
   bound is below the longest path when that path is infeasible (the arithmetic
   builtins: their proofs show the worst feasible path, `Builtins/Float/*/Worst.lean`).
2. **The bytecode meets the spec on concrete inputs.** The real program runs from a
   call entry (`entryState`, with `r1`/`r2` set) in the Lean semantics (`runRet`).
   On each input the check confirms that:
   * the run returns;
   * the spec's `pre` held;
   * `post` holds (the spec's own `post`, decided);
   * the CUs used are at most `cuBound`;
   * the frame, `pc`, `r6..r9` and `r10` are as `AbiOk` requires.

   The inputs are every pair of `Gen.specials`, the known worst-CU witnesses and
   `N` random draws (`Gen.pair`, `Gen.u64Arg`, `Gen.fixArg`).

Usage: `spec-check [N] [SEED]` (default `N = 20000` per builtin). Exits 1 on any
failure.
-/

open Sbpf Ieee754.Binary64 Ieee754.Gen Builtins.Float

namespace SpecCheck

/-! ## Longest path -/

abbrev M := StateT (Std.HashMap Nat Nat) (Except String)

/-- The longest path, in executed instructions, from slot `pc` to the `exit` of the
function it belongs to (memoised per slot). `stack` holds the slots on the current
path, so revisiting one is a loop (or recursion) and an error. -/
partial def longest (p : Program) (stack : List Nat) (pc : Nat) : M Nat := do
  if let some v := (← get)[pc]? then return v
  if stack.contains pc then throw s!"loop through slot {pc}"
  let stack := pc :: stack
  let some (i, k) := decode p.text pc | throw s!"no instruction at slot {pc}"
  let go (t : Int) : M Nat :=
    if t < 0 then throw s!"jump below 0 at slot {pc}" else longest p stack t.toNat
  let jt : Int := (pc : Int) + 1 + i.off.toInt
  let opc := i.opc.toNat
  let rest ← match opcCls i.opc with
    | .jmp | .jmp32 =>
      if opc = 0x95 then pure 0                                  -- exit
      else if opc = 0x85 then
        if i.src.val = 1 then
          let callee ← go ((pc : Int) + 1 + i.imm.toInt)          -- internal call
          let after ← go (pc + 1)
          pure (callee + after)
        else throw s!"syscall at slot {pc}"
      else if opc = 0x8d then throw s!"callx at slot {pc}"
      else if (i.opc >>> 4).toNat = 0 then go jt                 -- ja
      else pure (max (← go jt) (← go (pc + 1)))                  -- conditional
    | _ => go (pc + k)                                           -- lddw: k = 2
  let v := rest + 1
  modify (·.insert pc v)
  return v

def longestPath (pc : Nat) : Except String Nat :=
  (longest Builtins.Generated.program [] pc).run' {}

/-! ## Running the bytecode -/

/-- One builtin under test: its spec, deciders for `pre` and `post` (by unfolding
the spec, so they decide exactly the spec's propositions), and its inputs. -/
structure Target where
  name : String
  entry : Nat
  spec : Spec
  decPre : ∀ s, Decidable (spec.pre s)
  decPost : ∀ s s', Decidable (spec.post s s')
  /-- Fixed inputs (`r1`, `r2`). -/
  fixed : List (Bits × Bits)
  gen : Gen (Bits × Bits)

/-- Decide a spec component by unfolding the spec. -/
macro "spec_dec" sp:ident : term =>
  `(by intros; unfold $sp:ident; dsimp only; infer_instance)

def H (n : Nat) : Bits := BitVec.ofNat 64 n

def specialPairs : List (Bits × Bits) :=
  specials.toList.flatMap fun a => specials.toList.map fun b => (H a, H b)

def specialArgs : List (Bits × Bits) := specials.toList.map fun a => (H a, 0)

def u64Edges : List (Bits × Bits) :=
  [0, 1, 2 ^ 53, 2 ^ 53 + 1, 2 ^ 54 + 2, 2 ^ 63, 2 ^ 63 + 1024, 2 ^ 63 + 1025,
   2 ^ 64 - 1024, 2 ^ 64 - 1025, 2 ^ 64 - 1].map fun n => (H n, 0)

/-- The worst-case inputs, which use exactly the bound (the `worst_cu` scenarios of
`program-test/src/builtins/{adddf3,subdf3,muldf3,divdf3}.rs`). -/
def worst : List (Bits × Bits) :=
  [(H 0x4, H 0x8000000000000002), (H 0x11, H 0x4),
   (H 0x0004402403edd8b9, H 0x8004402403edd8be),
   (H 0x0000000780a645d3, H 0x0000000012b3f6ba)]

def targets : List Target := [
  ⟨"adddf3", adddf3Entry, adddf3Spec, spec_dec adddf3Spec, spec_dec adddf3Spec,
    worst ++ specialPairs, pair⟩,
  ⟨"subdf3", subdf3Entry, subdf3Spec, spec_dec subdf3Spec, spec_dec subdf3Spec,
    worst ++ specialPairs, pair⟩,
  ⟨"muldf3", muldf3Entry, muldf3Spec, spec_dec muldf3Spec, spec_dec muldf3Spec,
    worst ++ specialPairs, pair⟩,
  ⟨"divdf3", divdf3Entry, divdf3Spec, spec_dec divdf3Spec, spec_dec divdf3Spec,
    worst ++ specialPairs, pair⟩,
  ⟨"floatundidf", floatundidfEntry, floatundidfSpec, spec_dec floatundidfSpec,
    spec_dec floatundidfSpec, u64Edges ++ specialArgs, do return (← u64Arg, 0)⟩,
  ⟨"fixunsdfdi", fixunsdfdiEntry, fixunsdfdiSpec, spec_dec fixunsdfdiSpec,
    spec_dec fixunsdfdiSpec, specialArgs, do return (← fixArg, 0)⟩,
  ⟨"gedf2", gedf2Entry, gedf2Spec, spec_dec gedf2Spec, spec_dec gedf2Spec,
    specialPairs, pair⟩,
  ⟨"gtdf2", gtdf2Entry, gtdf2Spec, spec_dec gtdf2Spec, spec_dec gtdf2Spec,
    specialPairs, pair⟩]

/-- Run `t` on `(a, b)`: `none` if every check passes, else what failed; and the
CUs used. -/
def runOne (t : Target) (a b : Bits) : Option String × Nat :=
  let s := ((entryState t.entry 1000000).setReg 1 a).setReg 2 b
  if !(@decide _ (t.decPre s)) then (some "pre does not hold", 0) else
  match runRet Builtins.Generated.program 1000000 s with
  | .exit s' =>
    let used := s.cu - s'.cu
    -- `AbiOk`: the callee's frame `f` popped (the caller's frames are the rest of
    -- `s.frames`, compared by length since `Frame` has no `BEq`), `pc = f.retPc`,
    -- `r6..r9` and `r10` restored from `f`.
    let abi := match s.frames with
      | f :: rest => s'.frames.length == rest.length && s'.pc == f.retPc &&
          s'.regs 6 == f.savedRegs 0 && s'.regs 7 == f.savedRegs 1 &&
          s'.regs 8 == f.savedRegs 2 && s'.regs 9 == f.savedRegs 3 &&
          s'.regs 10 == f.savedFp
      | [] => false
    if !(@decide _ (t.decPost s s')) then (some s!"post fails, r0 = {hex (s'.regs 0)}", used)
    else if used > t.spec.cuBound s then (some s!"{used} CUs > bound {t.spec.cuBound s}", used)
    else if !abi then (some "frames/pc/r6..r10 not restored", used)
    else (none, used)
  | .fault f => (some s!"fault {repr f}", 0)
  | .next _ => (some "out of fuel", 0)

end SpecCheck

open SpecCheck in
def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 20000
  let seed := (args[1]? >>= String.toNat?).getD 0x5bec
  let mut g : Rng := ⟨seed.toUInt64⟩
  let mut bad := 0
  for t in targets do
    let bound := t.spec.cuBound (entryState t.entry 0)
    match longestPath t.entry with
    | .error e => IO.println s!"{t.name}: longest path: {e}"; bad := bad + 1
    | .ok l =>
      unless bound ≤ l do
        IO.println s!"{t.name}: cuBound {bound} > longest path {l}"; bad := bad + 1
    let mut fails := 0
    let mut maxCu := 0
    let mut wit := ""
    let mut inputs := t.fixed
    let (rand, g') := (List.range n).mapM (fun _ => t.gen) |>.run g
    g := g'
    inputs := inputs ++ rand
    for (a, b) in inputs do
      let (r, used) := runOne t a b
      if used > maxCu then
        maxCu := used
        wit := s!"({hex a}, {hex b})"
      if let some m := r then
        if fails < 10 then IO.println s!"  {t.name} {hex a} {hex b}: {m}"
        fails := fails + 1
    IO.println s!"{t.name}: {inputs.length} runs, {fails} failures, max CU {maxCu} at {wit}, cuBound {bound}"
    unless maxCu = bound do
      IO.println s!"{t.name}: no input uses cuBound {bound} CUs (max {maxCu})"; bad := bad + 1
    bad := bad + fails
  if bad = 0 then
    IO.println "spec-check: OK"
    return 0
  else
    IO.eprintln s!"spec-check: {bad} failures"
    return 1
