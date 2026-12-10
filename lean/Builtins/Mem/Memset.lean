import Builtins.Mem.Common
import Builtins.NoVacuity
import Builtins.Mem.Memset.Spec
import Builtins.Correct

/-!
# `memset` (`src/mem/memset.rs`)

The shipped bytecode (12 slots from the entry `e`) has no loop: LLVM unrolled the inline
path (`n ≤ INLINE_MEMSET_THRESHOLD = 2`) into straight-line byte stores.

```
e+0:  r6 = r1                     e+6:  goto e+10
e+1:  if r3 > 2 goto e+7          e+7:  r2 &= 0xff
e+2:  if r3 == 0 goto e+10        e+8:  r1 = r6
e+3:  *(u8 *)(r6 + 0) = w2        e+9:  call sol_memset_
e+4:  if r3 != 2 goto e+10        e+10: r0 = r6
e+5:  *(u8 *)(r6 + 1) = w2        e+11: exit
```

CU bound (instructions per path, the `call` counting 1 plus the syscall's
`memOpCost n = max(10, n / 250)`):
* `n > 2`: e+0, 1, 7, 8, 9, 10, 11: `7 + memOpCost n`;
* `n = 0`: e+0..2, 10, 11: 5; `n = 1`: e+0..4, 10, 11: 7;
  `n = 2`: e+0..6, 10, 11: 9; that is `5 + 2 n`.
Each is the exact cost of its path (`memset_cu_exact`), so one CU less on either branch
fails (`memset_not_tight_inline`, `memset_not_tight_sys`), as does the wrong fill byte
(`memset_not_wrong_byte`).
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memset").isSome

/-- The semantics of `memset`, the same for every build: `memsetSpec` without its bound
(`Builtins/Correct.lean`). -/
def memsetSem : SemSpec := memsetSpec.sem

/-- The bytecode of `memset` meets `memsetSpec`. -/
theorem memset_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) (memsetSem.withBound memsetSpec.cuBound) :=
  show Verified _ _ memsetSpec from
  ⟨by mem_vcgen (a := {}) [memsetSpec, V3, Writable, Filled, writeLE, fillMem],
   feasible_of_memEntry (cu := 9) (r1 := 0x300000000) (r2 := 0x2a) (r3 := 2) (r4 := 0)
     (by mem_feasible [memsetSpec, V3]) (by mem_feasible [memsetSpec]),
   fun _ _ => rfl⟩

/-- Every build of `memset` must meet `memsetSem`: this one does (within the harness bound). -/
theorem memset_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSem :=
  memset_verified.correct

/-! ## No vacuity

One CU less on either path, or the wrong fill byte, fails: refuted from the run
(`Sbpf/NoVacuity.lean`). -/

def memsetSpecTightInline : Spec :=
  { memsetSpec with cuBound := fun s => if 2 < (s.regs 3).toNat then 7 + memOpCost (s.regs 3).toNat else 4 + 2 * (s.regs 3).toNat }
def memsetSpecTightSys : Spec :=
  { memsetSpec with cuBound := fun s => if 2 < (s.regs 3).toNat then 6 + memOpCost (s.regs 3).toNat else 5 + 2 * (s.regs 3).toNat }
def memsetSemWrongByte : SemSpec :=
  { memsetSem with post := fun s s' => Filled s'.mem (s.regs 1) (s.regs 3).toNat ((s.regs 2).setWidth 8 + 1) }

/-- Every run of `memset` takes exactly `memsetSpec.cuBound` CUs (each path's bound is its
length). The meter is assumed large (`2^64`) so that the bound needs no case split. -/
def memsetCuSpec : Spec :=
  { memsetSpec with pre := fun s => memsetSpec.pre s ∧ 2 ^ 64 ≤ s.cu,
                    post := fun s s' => s'.cu + memsetSpec.cuBound s = s.cu }

theorem memset_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetCuSpec := by
  mem_vcgen (a := {}) [memsetCuSpec, memsetSpec, V3, Writable, Filled, writeLE, fillMem]

/-- `memset(0x300000000, 0x2a, n)` (the heap) with `2^64` CUs. -/
abbrev memsetWitness (n : BitVec 64) : State :=
  memEntry ((Builtins.Generated.entry "memset").getD 0) (2 ^ 64) 0x300000000 0x2a n 0

theorem memset_not_wrong_byte :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSemWrongByte :=
  have hp : memsetSpec.pre (memsetWitness 2) := by mem_feasible [memsetSpec, V3]
  Correct.refute_post (sp := memsetSpec) memset_verified.sat memset_verified.cuIndep (memsetWitness 2)
    (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      have := h.2 0 (by mem_feasible [])
      have := h' 0 (by mem_feasible [])
      simp_all

/-- `n = 2` takes 9 CUs. -/
theorem memset_not_tight_inline :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSpecTightInline :=
  memset_cu_exact.refute_cu (memsetWitness 2) (by mem_feasible [memsetSpec, V3])
    ⟨by mem_feasible [memsetSpec, V3], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memsetCuSpec, memsetSpec]) (by mem_feasible [memsetSpecTightInline])
    (fun _ h => h) (by mem_feasible [memsetSpec, memsetSpecTightInline])

/-- `n = 3` (the syscall) takes 17 CUs. -/
theorem memset_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSpecTightSys :=
  memset_cu_exact.refute_cu (memsetWitness 3) (by mem_feasible [memsetSpec, V3])
    ⟨by mem_feasible [memsetSpec, V3], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memsetCuSpec, memsetSpec]) (by mem_feasible [memsetSpecTightSys])
    (fun _ h => h) (by mem_feasible [memsetSpec, memsetSpecTightSys])

end Builtins.Mem
