import Builtins.Mem.Common
import Builtins.NoVacuity
import Builtins.Mem.Memcpy.Spec
import Builtins.Correct

/-!
# `memcpy` (`src/mem/memcpy.rs`)

The shipped bytecode (13 slots from the entry `e`) has no loop: `copy_forward` for
`n ≤ INLINE_MEMCPY_THRESHOLD = 2` is straight-line code.

```
e+0:  r6 = r1                     e+7:  *(u8 *)(r6 + 1) = w1
e+1:  if r3 > 2 goto e+9          e+8:  goto e+11
e+2:  if r3 == 0 goto e+11        e+9:  r1 = r6
e+3:  w1 = *(u8 *)(r2 + 0)        e+10: call sol_memcpy_
e+4:  *(u8 *)(r6 + 0) = w1        e+11: r0 = r6
e+5:  if r3 != 2 goto e+11        e+12: exit
e+6:  w1 = *(u8 *)(r2 + 1)
```

`sol_memcpy_` faults when the ranges overlap (`nonoverlapping`), equal pointers
included, and `memcpy` forwards every `n > 2` to it. So the spec requires
`Disjoint dst src n ∨ (dst = src ∧ n ≤ 2)` (`Disjoint` on the unwrapped addresses):
equal pointers only on the inline path, where they happen to work. That path
stores `dst` before it reads `src + 1`, so the store must not change that byte:
for disjoint ranges it is another address, and for `dst = src` the store writes the
value already there (`src[0]` back to `src[0]`). LLVM's `llvm.memcpy` allows
`dst == src` for any `n`; for `n > 2` this `memcpy` aborts on it, a documented
departure (README, CONTRIBUTING).

CU bound (`memcpyCost`): `n > 2`: `e+0, 1, 9, 10, 11, 12` = `6 + memOpCost n`;
`n = 0`: 5, `n = 1`: 8, `n = 2`: 11, that is `5 + 3 n`. Exact per path.
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memcpy").isSome

/-- The semantics of `memcpy`, the same for every build: `memcpySpec` without its bound
(`Builtins/Correct.lean`). -/
def memcpySem : SemSpec := memcpySpec.sem

theorem memcpy_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) (memcpySem.withBound memcpySpec.cuBound) :=
  show Verified _ _ memcpySpec from
  ⟨by mem_vcgen [memcpySpec, memcpyCost, V3, Writable, Readable, Disjoint, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left'],
   feasible_of_memEntry (cu := 11) (r1 := 0x300000000) (r2 := 0x300000010) (r3 := 2) (r4 := 0)
     (by mem_feasible [memcpySpec, V3, Disjoint]) (by mem_feasible [memcpySpec, memcpyCost]),
   fun _ _ => rfl⟩

/-- Every build of `memcpy` must meet `memcpySem`: this one does (within the harness bound). -/
theorem memcpy_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySem :=
  memcpy_verified.correct

/-! ## No vacuity

Refuted from the run (`Sbpf/NoVacuity.lean`): a wrong byte in the post
(`memcpy_not_wrong_byte`), and one CU less on each path (`memcpy_cu_exact` pins every
path's cost: `memcpy_not_tight_inline`, `_sys`, and `_same`, the inline path with
`dst = src`, which also shows that the pre's equal-pointer case is reachable).

Allowing any overlap is refuted by a run that faults (`memcpy_not_overlap`):
`memcpy(p, p, 3)` reaches the syscall, which rejects equal pointers as an overlapping
copy (`Satisfies.refute_fault`). -/

def memcpySpecTightInline : Spec :=
  { memcpySpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if n ≤ 2 then 4 + 3 * n else memcpyCost n }
def memcpySpecTightSys : Spec :=
  { memcpySpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if 2 < n then 5 + memOpCost n else memcpyCost n }
def memcpySpecTightSame : Spec :=
  { memcpySpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if n ≤ 2 ∧ s.regs 1 = s.regs 2 then 4 + 3 * n else memcpyCost n }
def memcpySpecOverlap : Spec :=
  { memcpySpec with
    pre := fun s => V3 s ∧ Writable s (s.regs 1) (s.regs 3).toNat ∧ Readable s (s.regs 2) (s.regs 3).toNat ∧
      StackOk s ∧ OffScratch s (s.regs 1) (s.regs 3).toNat ∧ OffScratch s (s.regs 2) (s.regs 3).toNat }

def memcpySemWrongByte : SemSpec :=
  { memcpySem with post := fun s s' => (∀ k, k < (s.regs 3).toNat →
      s'.mem (s.regs 1 + BitVec.ofNat 64 k) = s.mem (s.regs 2 + BitVec.ofNat 64 k) + 1) }

/-- Every run of `memcpy` takes exactly `memcpySpec.cuBound` CUs (`memcpyCost` is exact per
path). The meter is assumed large (`2^64`) so that the bound needs no case split. -/
def memcpyCuSpec : Spec :=
  { memcpySpec with pre := fun s => memcpySpec.pre s ∧ 2 ^ 64 ≤ s.cu,
                    post := fun s s' => s'.cu + memcpySpec.cuBound s = s.cu }

theorem memcpy_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpyCuSpec := by
  mem_vcgen [memcpyCuSpec, memcpySpec, memcpyCost, V3, Writable, Readable, Disjoint, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left']

/-- `memcpy(dst, 0x300000010, n)` (the heap) with `2^64` CUs. -/
abbrev memcpyWitness (dst n : BitVec 64) : State :=
  memEntry ((Builtins.Generated.entry "memcpy").getD 0) (2 ^ 64) dst 0x300000010 n 0

theorem memcpy_not_wrong_byte :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySemWrongByte :=
  have hp : memcpySpec.pre (memcpyWitness 0x300000000 2) := by mem_feasible [memcpySpec, V3, Disjoint]
  Correct.refute_post (sp := memcpySpec) memcpy_verified.sat memcpy_verified.cuIndep
    (memcpyWitness 0x300000000 2) (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      have := h.2 0 (by mem_feasible [])
      have := h' 0 (by mem_feasible [])
      simp_all

/-- `n = 2`, disjoint: 11 CUs. -/
theorem memcpy_not_tight_inline :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecTightInline :=
  memcpy_cu_exact.refute_cu (memcpyWitness 0x300000000 2) (by mem_feasible [memcpySpec, V3, Disjoint])
    ⟨by mem_feasible [memcpySpec, V3, Disjoint], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memcpyCuSpec, memcpySpec, memcpyCost]) (by mem_feasible [memcpySpecTightInline, memcpyCost])
    (fun _ h => h) (by mem_feasible [memcpySpec, memcpyCost, memcpySpecTightInline])

/-- `n = 3`, disjoint (the syscall): 16 CUs. -/
theorem memcpy_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecTightSys :=
  memcpy_cu_exact.refute_cu (memcpyWitness 0x300000000 3) (by mem_feasible [memcpySpec, V3, Disjoint])
    ⟨by mem_feasible [memcpySpec, V3, Disjoint], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memcpyCuSpec, memcpySpec, memcpyCost]) (by mem_feasible [memcpySpecTightSys, memcpyCost])
    (fun _ h => h) (by mem_feasible [memcpySpec, memcpyCost, memcpySpecTightSys])

/-- `n = 2`, `dst = src` (inline): 11 CUs. -/
theorem memcpy_not_tight_same :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecTightSame :=
  memcpy_cu_exact.refute_cu (memcpyWitness 0x300000010 2) (by mem_feasible [memcpySpec, V3, Disjoint])
    ⟨by mem_feasible [memcpySpec, V3, Disjoint], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memcpyCuSpec, memcpySpec, memcpyCost]) (by mem_feasible [memcpySpecTightSame, memcpyCost])
    (fun _ h => h) (by mem_feasible [memcpySpec, memcpyCost, memcpySpecTightSame])

/-- `memcpy(p, p, 3)` faults: for `n > 2` the bytecode calls `sol_memcpy_`, which
rejects equal pointers as an overlapping copy. So the pre cannot allow overlap. -/
theorem memcpy_not_overlap :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecOverlap :=
  Satisfies.refute_fault (memcpyWitness 0x300000010 3) (by mem_feasible [memcpySpecOverlap, V3])
    rfl (by simp [memEntry]) (by mem_feasible [memcpySpecOverlap, memcpySpec, memcpyCost]) (n := 20) (by
      rw [runRet, runDepth_eq_runDepthV]
      decide +kernel)

end Builtins.Mem
