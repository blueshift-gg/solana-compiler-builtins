import Builtins.NoVacuity
import Builtins.Mem.Memcmp.WordEq
import Builtins.Mem.Memcmp.WordNe

/-!
# `memcmp` (`src/mem/memcmp.rs`)

`memcmp_verified`: the bytecode of `memcmp` meets `memcmpSpec`, and the no-vacuity checks.
The CFG, the annotation, the CU bound and the proof scripts are in
`Builtins/Mem/Memcmp/Annot.lean`; the word loop's obligation is proved in
`Memcmp/WordEq.lean` and `Memcmp/WordNe.lean`, the others here.
-/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memcmp").isSome

section
-- At most 250k heartbeats each (Lean 4.36); the cap leaves 4x headroom.
set_option maxHeartbeats 1000000

theorem memcmp_vc_entry :
    EntryVC Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpec
      (memcmpAnnot ((Builtins.Generated.entry "memcmp").getD 0)) := by
  memcmp_run
  memcmp_entry_tac

theorem memcmp_vc_byte :
    CutVC Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpec
      (memcmpAnnot ((Builtins.Generated.entry "memcmp").getD 0))
      ((Builtins.Generated.entry "memcmp").getD 0 + 65) := by
  memcmp_run
  memcmp_byte_tac

end

/-- The bytecode of `memcmp` meets `memcmpSpec`. -/
theorem memcmp_sat :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpec :=
  vcgen_sound_split (by simp only [CutsAnnotated, memcmpAnnot]; decide) @memcmp_vc_entry
    ⟨@CutVC.of_cases _ _ _ _ _ WordsEq @memcmp_vc_word_eq @memcmp_vc_word_ne, @memcmp_vc_byte⟩

/-- A call entry for the feasibility check: `a` in the heap, `b` 16 bytes later, two
bytes (the inline path), `r10` at the base of frame 1. -/
theorem memcmp_feasible (e : Nat) : memcmpSpec.Feasible Builtins.Generated.program e :=
  feasible_of_memEntry (cu := 28) (r1 := 0x300000000) (r2 := 0x300000010) (r3 := 2) (r4 := 0)
    (by mem_feasible [memcmpSpec, V3, StackOk, SlotFree]) (by mem_feasible [memcmpSpec, memcmpCost])

theorem memcmp_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpec :=
  ⟨memcmp_sat, memcmp_feasible _, fun _ _ => rfl⟩

/-! ## No vacuity

Refuted from the run (`Builtins/NoVacuity.lean`): the post with the result plus one
(`memcmp_not_wrong_post`), and one CU less on the paths whose cost a proof pins exactly:
`n = 0` (8 CUs), the syscall path `n > 32` (`memcmp_cu_straight`), and the byte loop for
`n = 1` with differing bytes (19 CUs, `memcmp_cu_byte1`).

The word loop's worst path (`8 ≤ n ≤ 32`, a difference in the last byte of the last word)
has no exact-cost proof: its cost depends on where the first difference is. That bound
is checked only syntactically: `memcmp_tac` fails on it with one CU less (the `example`
at the end of this section), which shows the proof script cannot prove it, not that it is
false. -/

def memcmpSpecTightWord : Spec :=
  { memcmpSpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if 8 ≤ n ∧ n ≤ 32 then 76 + 55 * (n / 8) else memcmpCost n }

def memcmpSpecTightByte : Spec :=
  { memcmpSpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if 1 ≤ n ∧ n < 8 then 9 + 9 * n else memcmpCost n }

def memcmpSpecTightZero : Spec :=
  { memcmpSpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if n = 0 then 7 else memcmpCost n }

def memcmpSpecTightSys : Spec :=
  { memcmpSpec with cuBound := fun s =>
      let n := (s.regs 3).toNat
      if 32 < n then 8 + memOpCost n else memcmpCost n }

/-- The result plus one. -/
def memcmpPostPlusOne (s s' : State) : Prop :=
  (s'.regs 0).setWidth 32 = BitVec.ofInt 32 (memcmpResult s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat + 1)

/-- The straight-line paths, `n = 0` and the syscall path `n > 32`, take exactly
`memcmpCost n` CUs. The loops' cut points get the invariant `False`: these paths miss
them. -/
def memcmpCuSpec : Spec where
  pre s := memcmpSpec.pre s ∧ (32 < (s.regs 3).toNat ∨ (s.regs 3).toNat = 0) ∧ 2 ^ 64 ≤ s.cu
  post s s' := s'.cu + memcmpCost (s.regs 3).toNat = s.cu
  writes := memcmpSpec.writes
  cuBound := memcmpSpec.cuBound

def memcmpCuAnnot (e : Nat) : Annot Builtins.Generated.program where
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

/-- The proofs of `memcmpCuSpec` (at entry `e`) and `memcmpCu1Spec`, shared with `bcmp`. -/
syntax (name := memcmpCuTac) "memcmp_cu_tac" term:max : tactic
syntax (name := memcmpCu1Tac) "memcmp_cu1_tac" : tactic

macro_rules
  | `(tactic| memcmp_cu_tac $e:term) => `(tactic| (
    vcgen_unfold (a := memcmpCuAnnot $e) [memcmpCuSpec, memcmpSpec, memcmpCuAnnot, memcmpCost, V3,
      Readable, StackOk, SlotFree, readLE_one]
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
      SlotFree, readLE_one]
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
theorem memcmp_cu_straight :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpCuSpec := by
  memcmp_cu_tac ((Builtins.Generated.entry "memcmp").getD 0)

set_option maxHeartbeats 20000000 in
theorem memcmp_cu_byte1 :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpCu1Spec := by
  memcmp_cu1_tac

/-- `a = 0x300000000`, `b = 0x300000010` (the heap), `n`, `2^64` CUs, memory zero
except byte `a`, which is `d`. -/
abbrev memcmpWitness (e : Nat) (n : BitVec 64) (d : BitVec 8) : State :=
  { memEntry e (2 ^ 64) 0x300000000 0x300000010 n 0 with
    mem := fun x => if x = 0x300000000 then d else 0 }

/-- Two posts that differ by one in the `i32` result contradict each other. -/
theorem ofInt32_ne_succ (r : Int) :
    BitVec.ofInt 32 r ≠ BitVec.ofInt 32 (r + 1) := by
  intro h
  have := congrArg BitVec.toInt h
  rw [BitVec.toInt_ofInt, BitVec.toInt_ofInt] at this
  simp only [Int.bmod] at this
  omega

theorem memcmp_not_wrong_post :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      { memcmpSpec with post := memcmpPostPlusOne } :=
  memcmp_verified.sat.refute_post (memcmpWitness _ 2 0) (by mem_feasible [memcmpSpec, V3, StackOk, SlotFree]) rfl
    (by simp [memEntry]) (by mem_feasible [memcmpSpec, memcmpCost]) fun s' h h' => by
      simp only [memcmpSpec, memcmpPostPlusOne] at h h'
      exact ofInt32_ne_succ _ (h.symm.trans h')

theorem memcmp_not_tight_zero :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightZero :=
  memcmp_cu_straight.refute_cu (memcmpWitness _ 0 0) (by mem_feasible [memcmpSpec, V3, StackOk, SlotFree])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, SlotFree], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightZero]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightZero])

theorem memcmp_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightSys :=
  memcmp_cu_straight.refute_cu (memcmpWitness _ 33 0) (by mem_feasible [memcmpSpec, V3, StackOk, SlotFree])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, SlotFree], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightSys, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightSys])

theorem memcmp_not_tight_byte :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightByte :=
  memcmp_cu_byte1.refute_cu (memcmpWitness _ 1 1) (by mem_feasible [memcmpSpec, V3, StackOk, SlotFree])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, SlotFree], by mem_feasible [], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCu1Spec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightByte, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpSpecTightByte])

set_option maxHeartbeats 20000000 in
example : True := by
  fail_if_success
    have _h : Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
        memcmpSpecTightWord := by
      memcmp_tac ((Builtins.Generated.entry "memcmp").getD 0) [memcmpSpecTightWord]
  trivial

/-! ## The post as a comparison

The post pins the `i32` result to the syscall's reference value `memcmpResult`; with
`Common`'s lemmas that is the sign of the lexicographic comparison. -/

/-- The `i32` result of a run meeting `memcmpSpec` is `memcmpResult`. -/
theorem memcmp_toInt {s s' : State} (h : memcmpSpec.post s s') :
    ((s'.regs 0).setWidth 32).toInt = memcmpResult s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat := by
  have hb := memcmpResult_bound s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat
  show _ = _
  rw [show (s'.regs 0).setWidth 32 = _ from h, toInt_ofInt32 _ hb.1 hb.2]

/-- `memcmp`'s result, as an `i32`, is negative / zero / positive exactly when
`a[0..n)` is lexicographically below / equal to / above `b[0..n)` (unsigned bytes). -/
theorem memcmp_sign {s s' : State} (h : memcmpSpec.post s s') :
    let a := s.regs 1; let b := s.regs 2; let n := (s.regs 3).toNat; let r := ((s'.regs 0).setWidth 32).toInt
    (r < 0 ↔ ∃ i, i < n ∧ PrefixEq s.mem a b i ∧ s.mem (a + BitVec.ofNat 64 i) < s.mem (b + BitVec.ofNat 64 i)) ∧
    (r = 0 ↔ PrefixEq s.mem a b n) ∧
    (0 < r ↔ ∃ i, i < n ∧ PrefixEq s.mem a b i ∧ s.mem (b + BitVec.ofNat 64 i) < s.mem (a + BitVec.ofNat 64 i)) := by
  simp only [memcmp_toInt h]
  exact ⟨memcmpResult_neg_iff _ _ _ _, memcmpResult_eq_zero_iff _ _ _ _, memcmpResult_pos_iff _ _ _ _⟩

end Builtins.Mem
