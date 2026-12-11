import Builtins.Mem.Memcmp.Annot

/-! # `memcmp`: the exact cost of the straight-line paths

`memcmpCuSpec` and `memcmpCu1Spec` (the cost of the paths `n = 0` and `n > 32`, and of the
byte loop for `n = 1` with differing bytes), their proof scripts (shared with `bcmp`), and
`memcmp_cu_straight_local` (on the code alone, from slot 0; `memcmp_cu_straight_at` wherever a
program holds it). `memcmp_cu_byte1_local` is in `Memcmp/Cu1.lean`: one heavy proof per module,
to keep each under about 3.5 GB. The no-vacuity checks that use them are in
`Builtins/Mem/Memcmp/General.lean`. -/

namespace Builtins.Mem

open Sbpf

/-- The straight-line paths, `n = 0` and the syscall path `n > 32`, take exactly
`memcmpCost n` CUs. The loops' cut points get the invariant `False`: these paths miss
them. -/
def memcmpCuSpec : Spec where
  pre s := memcmpSpec.pre s ∧ (32 < (s.regs 3).toNat ∨ (s.regs 3).toNat = 0) ∧ 2 ^ 64 ≤ s.cu
  post s s' := s'.cu + memcmpCost (s.regs 3).toNat = s.cu
  writes := memcmpSpec.writes
  cuBound := memcmpSpec.cuBound

def memcmpCuAnnot (e : Nat) : Annot Generated.Code.memcmp.prog where
  cuts := [e + 11, e + 65]
  inv j := if j = e + 11 ∨ j = e + 65 then some fun _ _ => False else none
  variant j := if j = e + 11 ∨ j = e + 65 then some fun _ _ => 0 else none

/-- The byte loop for `n = 1` with differing bytes takes 19 CUs (no cut points: the loop
runs once). -/
def memcmpCu1Spec : Spec where
  pre s := memcmpSpec.pre s ∧ (s.regs 3).toNat = 1 ∧ s.mem (s.regs 1) ≠ s.mem (s.regs 2) ∧ 2 ^ 64 ≤ s.cu
  post s s' := s'.cu + 19 = s.cu
  writes := memcmpSpec.writes
  cuBound := memcmpSpec.cuBound

/-- The proofs of `memcmpCuSpec` (at entry `e`) and `memcmpCu1Spec`. -/
syntax (name := memcmpCuTac) "memcmp_cu_tac" term:max : tactic
syntax (name := memcmpCu1Tac) "memcmp_cu1_tac" : tactic

macro_rules
  | `(tactic| memcmp_cu_tac $e:term) => `(tactic| (
    vcgen_unfold (a := memcmpCuAnnot $e) [memcmpCuSpec, memcmpSpec, memcmpCuAnnot, memcmpCost, V3,
      Readable, StackOk, offScratch_def, readLE_one]
    rename_i s0 hpre _
    obtain ⟨⟨⟨len, hlen, hreg⟩, hra, hrb, ⟨hs1, hs2, hs3⟩, hsa, hsb⟩, hn, hcu⟩ := hpre
    have hA := (s0.regs 1).isLt
    have hB := (s0.regs 2).isLt
    rw [hreg, accOk_v3Regions] at hra hrb
    have htr : translate s0.regions true (s0.regs 10 + 18446744073709551612#64) 4 =
        .ok { start := mmStackStart, len := maxCallDepth * stackFrameSize, writable := true } := by
      rw [hreg]; apply translate_v3_stack <;> (try simp only [toNat_add', BitVec.toNat_ofNat]) <;> omega
    simp only [htr, Except.ok.injEq, exists_eq_left']
    all_goals vcgen_split
    all_goals vcgen_destruct
    all_goals vcgen_canon
    all_goals first | vcgen_solve | (simp [mmStackStart]; omega)))
  | `(tactic| memcmp_cu1_tac) => `(tactic| (
    vcgen_unfold (a := { fuel := 30 }) [memcmpCu1Spec, memcmpSpec, memcmpCost, V3, Readable, StackOk,
      offScratch_def, readLE_one]
    rename_i s0 hpre _
    obtain ⟨⟨⟨len, hlen, hreg⟩, hra, hrb, ⟨hs1, hs2, hs3⟩, hsa, hsb⟩, hn, hne, hcu⟩ := hpre
    have hA := (s0.regs 1).isLt
    have hB := (s0.regs 2).isLt
    rw [hreg, accOk_v3Regions] at hra hrb
    all_goals vcgen_split
    all_goals vcgen_destruct
    all_goals vcgen_canon
    all_goals first | vcgen_solve | (simp [mmStackStart]; omega)))

set_option maxHeartbeats 20000000 in
theorem memcmp_cu_straight_local : Satisfies Generated.Code.memcmp.prog 0 memcmpCuSpec := by
  memcmp_cu_tac 0

theorem memcmp_cu_straight_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcmp) :
    Satisfies p e memcmpCuSpec :=
  memcmp_cu_straight_local.at_leaf memcmp_leaf h (by pc_free)

end Builtins.Mem
