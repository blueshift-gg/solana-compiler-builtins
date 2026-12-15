import Builtins.Mem.Common
import Builtins.Witness
import Builtins.Contains
import Builtins.Generated.Code.Memmove
import Builtins.Mem.Memmove.Spec
import Builtins.Correct

/-!
# `memmove` (`src/mem/memmove.rs`)

The shipped bytecode (`Builtins.Generated.Code.memmove`, 22 slots from the entry `e`) has no loop. The backward countdown
loop of `copy_backward` (`n ≤ INLINE_MEMMOVE_BACKWARD_THRESHOLD = 1`) is a single byte
copy, and LLVM merged the backward `n = 2` case into the syscall call:

```
e+0:  r6 = r1                     e+11: call sol_memmove_
e+1:  if r3 > 2 goto e+10         e+12: r0 = r6
e+2:  if r6 > r2 goto e+14        e+13: exit
e+3:  if r3 == 0 goto e+12        e+14: if r3 == 0 goto e+12
e+4:  w1 = *(u8 *)(r2 + 0)        e+15: if r3 == 2 goto e+19
e+5:  *(u8 *)(r6 + 0) = w1        e+16: w1 = *(u8 *)(r2 + 0)
e+6:  if r3 != 2 goto e+12        e+17: *(u8 *)(r6 + 0) = w1
e+7:  w1 = *(u8 *)(r2 + 1)        e+18: goto e+12
e+8:  *(u8 *)(r6 + 1) = w1        e+19: r1 = r6
e+9:  goto e+12                   e+20: r3 = 2
e+10: r1 = r6                     e+21: goto e+11
```

Overlap is allowed; the post is the copy of the **old** source bytes.

CU bound, the worst path for each `n`:
* `n > 2`: e+0, 1, 10, 11, 12, 13 = `6 + memOpCost n`;
* `n = 0`: 6 (either direction);
* `n = 1`: forward 9, backward e+0..2, 14..18, 12, 13 = 10;
* `n = 2`: forward 12, backward e+0..2, 14, 15, 19..21, then the
  call (`1 + memOpCost 2 = 11`), e+12, 13 = 21.

`memmoveCost` is the exact cost of every path, direction included (`memmove_cu_exact_at`).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.memmove`): the proofs run on the code alone
(`Generated.Code.memmove.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`.
`Builtins/Mem/Memmove.lean` states them for the harness at its entry.
-/

namespace Builtins.Mem

open Sbpf

/-- The code of `memmove` is a leaf: it stays in its slots and calls nothing (its `call` is
a syscall). -/
theorem memmove_leaf : Generated.Code.memmove.LeafOk := by leaf_ok

/-- The cut point after the function, `e + 22`, the slot after its last instruction (the
`goto e + 11` at `e + 21`), with invariant `False`: `simp` simplifies the dead fall-through
of that `goto` before it discards it, and the cut stops it there, whatever function the
linker places next (on the code alone, nothing: the text ends there). -/
def memmoveAnn (e : Nat) : Annot Generated.Code.memmove.prog where
  cuts := [e + 22]
  inv j := if j = e + 22 then some fun _ _ => False else none
  variant j := if j = e + 22 then some fun _ _ => 0 else none

/-- The semantics of `memmove`, the same for every build: `memmoveSpec` without its bound
(`Builtins/Correct.lean`). -/
def memmoveSem : SemSpec := memmoveSpec.sem

/-- The bytecode of `memmove` meets `memmoveSpec` (the code alone, from slot 0). -/
theorem memmove_sat_local : Satisfies Generated.Code.memmove.prog 0 memmoveSpec := by
  mem_vcgen (a := memmoveAnn 0) [memmoveAnn, memmoveSpec, V3, Writable, Readable, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left']

theorem memmoveSpec_feasible (p : Program) (e : Nat) : memmoveSpec.Feasible p e :=
  feasible_of_memEntry (cu := 21) (r1 := 0x300000001) (r2 := 0x300000000) (r3 := 2) (r4 := 0)
    (by mem_feasible [memmoveSpec, V3]) (by mem_feasible [memmoveSpec])

theorem memmove_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memmove) :
    Verified p e (memmoveSem.withBound memmoveSpec.cuBound) :=
  show Verified _ _ memmoveSpec from
  ⟨memmove_sat_local.at_leaf memmove_leaf h (by pc_free), memmoveSpec_feasible p e, fun _ _ => rfl⟩

/-- Every build of `memmove` must meet `memmoveSem`: this one does (within the harness bound). -/
theorem memmove_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memmove) :
    Correct p e memmoveSem :=
  (memmove_verified_at p e h).correct

/-! ## No vacuity

Refuted from the run (`Sbpf/NoVacuity.lean`): a wrong byte in the post
(`memmove_not_wrong_byte`), and one CU less on the backward two-byte path (through the
syscall) and on the syscall path (`memmove_not_tight2`, `memmove_not_tight_sys`). -/

def memmoveSpecTight2 : Spec :=
  { memmoveSpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if 2 < n then 6 + memOpCost n else if n = 0 then 6 else if n = 1 then 10 else 20 }
def memmoveSpecTightSys : Spec :=
  { memmoveSpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if 2 < n then 5 + memOpCost n else if n = 0 then 6 else if n = 1 then 10 else 21 }
def memmoveSemWrongByte : SemSpec :=
  { memmoveSem with post := fun s s' => (∀ k, k < (s.regs 3).toNat →
      s'.mem (s.regs 1 + BitVec.ofNat 64 k) = s.mem (s.regs 2 + BitVec.ofNat 64 k) + 1) }

/-- The exact cost of `memmove`: the bound, except that the forward inline paths
(`dst ≤ src`) are cheaper. -/
def memmoveCost (s : State) : Nat :=
  let n := (s.regs 3).toNat
  if 2 < n then 6 + memOpCost n else if n = 0 then 6
  else if s.regs 2 < s.regs 1 then (if n = 1 then 10 else 21) else (if n = 1 then 9 else 12)

/-- Every run of `memmove` takes exactly `memmoveCost` CUs. The meter is assumed large
(`2^64`) so that the bound needs no case split. -/
def memmoveCuSpec : Spec where
  pre s := memmoveSpec.pre s ∧ 2 ^ 64 ≤ s.cu
  post s s' := s'.cu + memmoveCost s = s.cu
  writes := memmoveSpec.writes
  cuBound := memmoveSpec.cuBound

theorem memmove_cu_exact_local : Satisfies Generated.Code.memmove.prog 0 memmoveCuSpec := by
  mem_vcgen (a := memmoveAnn 0) [memmoveAnn, memmoveCuSpec, memmoveCost, memmoveSpec, V3, Writable, Readable, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left']

theorem memmove_cu_exact_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memmove) :
    Satisfies p e memmoveCuSpec :=
  memmove_cu_exact_local.at_leaf memmove_leaf h (by pc_free)

/-- `memmove(0x300000001, 0x300000000, n)` (the heap, `dst > src`) at slot `e` with `2^64`
CUs. -/
abbrev memmoveWitness (e : Nat) (n : BitVec 64) : State :=
  memEntry e (2 ^ 64) 0x300000001 0x300000000 n 0

theorem memmove_not_wrong_byte_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memmove) :
    ¬ Correct p e memmoveSemWrongByte :=
  have hp : memmoveSpec.pre (memmoveWitness e 2) := by mem_feasible [memmoveSpec, V3]
  Correct.refute_post (sp := memmoveSpec) (memmove_verified_at p e h).sat
    (memmove_verified_at p e h).cuIndep (memmoveWitness e 2)
    (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      have := h.2 0 (by mem_feasible [])
      have := h' 0 (by mem_feasible [])
      simp_all

/-- `n = 2`, backward: 21 CUs. -/
theorem memmove_not_tight2_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memmove) :
    ¬ Satisfies p e memmoveSpecTight2 :=
  (memmove_cu_exact_at p e h).refute_cu (memmoveWitness e 2) (by mem_feasible [memmoveSpec, V3])
    ⟨by mem_feasible [memmoveSpec, V3], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memmoveCuSpec, memmoveSpec]) (by mem_feasible [memmoveSpecTight2])
    (fun _ h => h) (by mem_feasible [memmoveCost, memmoveSpecTight2])

/-- `n = 3` (the syscall): 16 CUs. -/
theorem memmove_not_tight_sys_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memmove) :
    ¬ Satisfies p e memmoveSpecTightSys :=
  (memmove_cu_exact_at p e h).refute_cu (memmoveWitness e 3) (by mem_feasible [memmoveSpec, V3])
    ⟨by mem_feasible [memmoveSpec, V3], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memmoveCuSpec, memmoveSpec]) (by mem_feasible [memmoveSpecTightSys])
    (fun _ h => h) (by mem_feasible [memmoveCost, memmoveSpecTightSys])

end Builtins.Mem
