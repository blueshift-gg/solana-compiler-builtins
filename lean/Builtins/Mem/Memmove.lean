import Builtins.Mem.Common
import Builtins.NoVacuity
import Builtins.Mem.Memmove.Spec
import Builtins.Correct

/-!
# `memmove` (`src/mem/memmove.rs`)

The shipped bytecode (22 slots from the entry `e`) has no loop. The backward countdown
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

`memmoveCost` is the exact cost of every path, direction included (`memmove_cu_exact`).
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memmove").isSome

/-- The cut point after the function, `e + 22`, the slot after its last instruction (the
`goto e + 11` at `e + 21`), with invariant `False`: `simp` simplifies the dead fall-through
of that `goto` before it discards it, and the cut stops it there, whatever function the
linker places next. -/
def memmoveAnn (e : Nat) : Annot Builtins.Generated.program where
  cuts := [e + 22]
  inv j := if j = e + 22 then some fun _ _ => False else none
  variant j := if j = e + 22 then some fun _ _ => 0 else none

/-- The semantics of `memmove`, the same for every build: `memmoveSpec` without its bound
(`Builtins/Correct.lean`). -/
def memmoveSem : SemSpec := memmoveSpec.sem

theorem memmove_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) (memmoveSem.withBound memmoveSpec.cuBound) :=
  show Verified _ _ memmoveSpec from
  ⟨by mem_vcgen (a := memmoveAnn ((Builtins.Generated.entry "memmove").getD 0)) [memmoveAnn, memmoveSpec, V3, Writable, Readable, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left'],
   feasible_of_memEntry (cu := 21) (r1 := 0x300000001) (r2 := 0x300000000) (r3 := 2) (r4 := 0)
     (by mem_feasible [memmoveSpec, V3]) (by mem_feasible [memmoveSpec]),
   fun _ _ => rfl⟩

/-- Every build of `memmove` must meet `memmoveSem`: this one does (within the harness bound). -/
theorem memmove_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSem :=
  memmove_verified.correct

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

theorem memmove_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveCuSpec := by
  mem_vcgen (a := memmoveAnn ((Builtins.Generated.entry "memmove").getD 0)) [memmoveAnn, memmoveCuSpec, memmoveCost, memmoveSpec, V3, Writable, Readable, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left']

/-- `memmove(0x300000001, 0x300000000, n)` (the heap, `dst > src`) with `2^64` CUs. -/
abbrev memmoveWitness (n : BitVec 64) : State :=
  memEntry ((Builtins.Generated.entry "memmove").getD 0) (2 ^ 64) 0x300000001 0x300000000 n 0

theorem memmove_not_wrong_byte :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSemWrongByte :=
  have hp : memmoveSpec.pre (memmoveWitness 2) := by mem_feasible [memmoveSpec, V3]
  Correct.refute_post (sp := memmoveSpec) memmove_verified.sat memmove_verified.cuIndep (memmoveWitness 2)
    (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      have := h.2 0 (by mem_feasible [])
      have := h' 0 (by mem_feasible [])
      simp_all

/-- `n = 2`, backward: 21 CUs. -/
theorem memmove_not_tight2 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSpecTight2 :=
  memmove_cu_exact.refute_cu (memmoveWitness 2) (by mem_feasible [memmoveSpec, V3])
    ⟨by mem_feasible [memmoveSpec, V3], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memmoveCuSpec, memmoveSpec]) (by mem_feasible [memmoveSpecTight2])
    (fun _ h => h) (by mem_feasible [memmoveCost, memmoveSpecTight2])

/-- `n = 3` (the syscall): 16 CUs. -/
theorem memmove_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSpecTightSys :=
  memmove_cu_exact.refute_cu (memmoveWitness 3) (by mem_feasible [memmoveSpec, V3])
    ⟨by mem_feasible [memmoveSpec, V3], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memmoveCuSpec, memmoveSpec]) (by mem_feasible [memmoveSpecTightSys])
    (fun _ h => h) (by mem_feasible [memmoveCost, memmoveSpecTightSys])

end Builtins.Mem
