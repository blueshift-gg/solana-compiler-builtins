import Builtins.Mem.Common
import Builtins.Witness
import Builtins.Contains
import Builtins.Generated.Code.Memcpy
import Builtins.Mem.Memcpy.Spec
import Builtins.Correct

/-!
# `memcpy` (`src/mem/memcpy.rs`)

The shipped bytecode (`Builtins.Generated.Code.memcpy`, 13 slots from the entry `e`) has no loop: `copy_forward` for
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

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.memcpy`): the proofs run on the code alone
(`Generated.Code.memcpy.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf` (and the
faulting run by `runRet_at_leaf`). `Builtins/Mem/Memcpy.lean` states them for the harness at
its entry.
-/

namespace Builtins.Mem

open Sbpf

/-- The code of `memcpy` is a leaf: it stays in its slots and calls nothing (its `call` is
a syscall). -/
theorem memcpy_leaf : Generated.Code.memcpy.LeafOk := by leaf_ok

/-- The semantics of `memcpy`, the same for every build: `memcpySpec` without its bound
(`Builtins/Correct.lean`). -/
def memcpySem : SemSpec := memcpySpec.sem

/-- The bytecode of `memcpy` meets `memcpySpec` (the code alone, from slot 0). -/
theorem memcpy_sat_local : Satisfies Generated.Code.memcpy.prog 0 memcpySpec := by
  mem_vcgen [memcpySpec, memcpyCost, V3, Writable, Readable, Disjoint, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left']

theorem memcpySpec_feasible (p : Program) (e : Nat) : memcpySpec.Feasible p e :=
  feasible_of_memEntry (cu := 11) (r1 := 0x300000000) (r2 := 0x300000010) (r3 := 2) (r4 := 0)
    (by mem_feasible [memcpySpec, V3, Disjoint]) (by mem_feasible [memcpySpec, memcpyCost])

theorem memcpy_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    Verified p e (memcpySem.withBound memcpySpec.cuBound) :=
  show Verified _ _ memcpySpec from
  ⟨memcpy_sat_local.at_leaf memcpy_leaf h (by pc_free), memcpySpec_feasible p e, fun _ _ => rfl⟩

/-- Every build of `memcpy` must meet `memcpySem`: this one does (within the harness bound). -/
theorem memcpy_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    Correct p e memcpySem :=
  (memcpy_verified_at p e h).correct

/-! ## No vacuity

Refuted from the run (`Sbpf/NoVacuity.lean`): a wrong byte in the post
(`memcpy_not_wrong_byte_at`), and one CU less on each path (`memcpy_cu_exact_at` pins every
path's cost: `memcpy_not_tight_inline_at`, `_sys_at`, and `_same_at`, the inline path with
`dst = src`, which also shows that the pre's equal-pointer case is reachable).

Allowing any overlap is refuted by a run that faults (`memcpy_not_overlap_at`):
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

theorem memcpy_cu_exact_local : Satisfies Generated.Code.memcpy.prog 0 memcpyCuSpec := by
  mem_vcgen [memcpyCuSpec, memcpySpec, memcpyCost, V3, Writable, Readable, Disjoint, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left']

theorem memcpy_cu_exact_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    Satisfies p e memcpyCuSpec :=
  memcpy_cu_exact_local.at_leaf memcpy_leaf h (by pc_free)

/-- `memcpy(dst, 0x300000010, n)` (the heap) at slot `e` with `2^64` CUs. -/
abbrev memcpyWitness (e : Nat) (dst n : BitVec 64) : State :=
  memEntry e (2 ^ 64) dst 0x300000010 n 0

theorem memcpy_not_wrong_byte_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    ¬ Correct p e memcpySemWrongByte :=
  have hp : memcpySpec.pre (memcpyWitness e 0x300000000 2) := by mem_feasible [memcpySpec, V3, Disjoint]
  Correct.refute_post (sp := memcpySpec) (memcpy_verified_at p e h).sat
    (memcpy_verified_at p e h).cuIndep (memcpyWitness e 0x300000000 2) (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      have := h.2 0 (by mem_feasible [])
      have := h' 0 (by mem_feasible [])
      simp_all

/-- `n = 2`, disjoint: 11 CUs. -/
theorem memcpy_not_tight_inline_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    ¬ Satisfies p e memcpySpecTightInline :=
  (memcpy_cu_exact_at p e h).refute_cu (memcpyWitness e 0x300000000 2) (by mem_feasible [memcpySpec, V3, Disjoint])
    ⟨by mem_feasible [memcpySpec, V3, Disjoint], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memcpyCuSpec, memcpySpec, memcpyCost]) (by mem_feasible [memcpySpecTightInline, memcpyCost])
    (fun _ h => h) (by mem_feasible [memcpySpec, memcpyCost, memcpySpecTightInline])

/-- `n = 3`, disjoint (the syscall): 16 CUs. -/
theorem memcpy_not_tight_sys_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    ¬ Satisfies p e memcpySpecTightSys :=
  (memcpy_cu_exact_at p e h).refute_cu (memcpyWitness e 0x300000000 3) (by mem_feasible [memcpySpec, V3, Disjoint])
    ⟨by mem_feasible [memcpySpec, V3, Disjoint], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memcpyCuSpec, memcpySpec, memcpyCost]) (by mem_feasible [memcpySpecTightSys, memcpyCost])
    (fun _ h => h) (by mem_feasible [memcpySpec, memcpyCost, memcpySpecTightSys])

/-- `n = 2`, `dst = src` (inline): 11 CUs. -/
theorem memcpy_not_tight_same_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    ¬ Satisfies p e memcpySpecTightSame :=
  (memcpy_cu_exact_at p e h).refute_cu (memcpyWitness e 0x300000010 2) (by mem_feasible [memcpySpec, V3, Disjoint])
    ⟨by mem_feasible [memcpySpec, V3, Disjoint], by simp [memEntry]⟩ rfl (by simp [memEntry])
    (by mem_feasible [memcpyCuSpec, memcpySpec, memcpyCost]) (by mem_feasible [memcpySpecTightSame, memcpyCost])
    (fun _ h => h) (by mem_feasible [memcpySpec, memcpyCost, memcpySpecTightSame])

/-- `memcpy(p, p, 3)` on the code alone faults in the syscall. -/
theorem memcpy_overlap_faults_local :
    (runRet Generated.Code.memcpy.prog 20 (memcpyWitness 0 0x300000010 3)).faultOf = some .syscall := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `memcpy(p, p, 3)` faults: for `n > 2` the bytecode calls `sol_memcpy_`, which
rejects equal pointers as an overlapping copy. So the pre cannot allow overlap. -/
theorem memcpy_not_overlap_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcpy) :
    ¬ Satisfies p e memcpySpecOverlap :=
  Satisfies.refute_fault (memcpyWitness e 0x300000010 3) (by mem_feasible [memcpySpecOverlap, V3])
    rfl (by simp [memEntry]) (by mem_feasible [memcpySpecOverlap, memcpySpec, memcpyCost]) (n := 20)
    (runRet_at_leaf (s := memcpyWitness 0 0x300000010 3) memcpy_leaf h rfl (by simp [memEntry]) rfl
      memcpy_overlap_faults_local trivial)

end Builtins.Mem
