import Builtins.NoVacuity
import Builtins.Mem.Memcmp.WordEq
import Builtins.Mem.Memcmp.WordNe
import Builtins.Mem.Memcmp.WorstByte
import Builtins.Mem.Memcmp.WorstWord
import Builtins.Mem.Memcmp.WorstWord4
import Builtins.Correct

/-!
# `memcmp` (`src/mem/memcmp.rs`)

`memcmp_verified`: the bytecode of `memcmp` meets `memcmpSpec`, and the no-vacuity checks.
The CFG, the annotation, the CU bound and the proof scripts are in
`Builtins/Mem/Memcmp/Annot.lean`; the word loop's obligation is proved in
`Memcmp/WordEq.lean` and `Memcmp/WordNe.lean`, the others here. The exact costs of the
worst inputs, for the no-vacuity checks, are in `Memcmp/Worst*.lean`.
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
    (by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def]) (by mem_feasible [memcmpSpec, memcmpCost])

/-- The semantics of `memcmp`, the same for every build: `memcmpSpec` without its bound
(`Builtins/Correct.lean`). -/
def memcmpSem : SemSpec := memcmpSpec.sem

theorem memcmp_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      (memcmpSem.withBound memcmpSpec.cuBound) :=
  ⟨memcmp_sat, memcmp_feasible _, fun _ _ => rfl⟩

/-- Every build of `memcmp` must meet `memcmpSem`: this one does (within the harness bound). -/
theorem memcmp_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSem :=
  memcmp_verified.correct

/-! ## No vacuity

Refuted from the run (`Sbpf/NoVacuity.lean`): the post with the result plus one
(`memcmp_not_wrong_post`), and the CU bound one lower at every length `n` it can be tested
at: `memcmp_not_tight_at k` refutes `memcmpCost k - 1` at `n = k`, for every
`k ≤ 2^32`, which is every length the pre admits (`memcmpSpec_len_le`: the ranges lie in
one region, and the input region, the largest, is at most 4 GiB). For `n > 32` the input
is `memcmp(p, p, n)` at the start of a 4 GiB input region (`memcmpBigState`; on a cluster,
the instruction's accounts). So `memcmpCost` is tight at each `n` separately, on every path class:

* `n = 0` and the syscall path `n > 32`: `memcmp_cu_straight` (any `n`) pins the cost to
  `memcmpCost n` on every input;
* the byte loop, `1 ≤ n ≤ 7`: `memcmp_cu_worst_byte` (difference in the last byte,
  `10 + 9 n`; one proof per `n`, `Memcmp/WorstByte.lean`);
* the word loop, `8 ≤ n ≤ 32`: `memcmp_cu_worst_word` (difference in the last byte of the
  last word the loop compares, `77 + 55 (n / 8)`; one proof per `n / 8` that covers every
  `n % 8`, since the input depends only on `n / 8` and the tail bytes are never read;
  `Memcmp/WorstWord.lean`, `Memcmp/WorstWord4.lean`).

`Memcmp/Worst.lean` explains the choice of the worst inputs. The checks against the
`memcmpSpecTight*` specs (the bound one lower on a whole path class) are the earlier, more
specific form: `memcmp_not_tight_zero`, `memcmp_not_tight_sys` (at `n = 33`),
`memcmp_not_tight_byte` (at `n = 1`, from `memcmp_cu_byte1`, a proof for every input with
differing bytes) and `memcmp_not_tight_word` (at `n = 8`). -/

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
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      { memcmpSem with post := memcmpPostPlusOne } :=
  have hp : memcmpSpec.pre (memcmpWitness ((Builtins.Generated.entry "memcmp").getD 0) 2 0) := by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def]
  Correct.refute_post (sp := memcmpSpec) memcmp_verified.sat memcmp_verified.cuIndep (memcmpWitness _ 2 0)
    (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      simp only [memcmpSpec, memcmpPostPlusOne] at h h'
      exact ofInt32_ne_succ _ (h.symm.trans h')

theorem memcmp_not_tight_zero :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightZero :=
  memcmp_cu_straight.refute_cu (memcmpWitness _ 0 0) (by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightZero]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightZero])

theorem memcmp_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightSys :=
  memcmp_cu_straight.refute_cu (memcmpWitness _ 33 0) (by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightSys, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightSys])

theorem memcmp_not_tight_byte :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightByte :=
  memcmp_cu_byte1.refute_cu (memcmpWitness _ 1 1) (by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCu1Spec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightByte, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpSpecTightByte])

/-- The worst input of `Memcmp/Worst.lean` (`memcmpWorstMem d`, `a = 0x300000000`,
`b = 0x300000040`) at entry `e`, with length `n` and `2^64` CUs. -/
abbrev memcmpWorstState (e n d : Nat) : State :=
  { memEntry e (2 ^ 64) 0x300000000 0x300000040 (BitVec.ofNat 64 n) 0 with mem := memcmpWorstMem d }

theorem memcmpWorstState_pre {e n d : Nat} (hn : n ≤ 32704) :
    memcmpSpec.pre (memcmpWorstState e n d) := by
  mem_feasible [memcmpSpec, V3, StackOk, offScratch_def]
  omega

theorem memcmpWorstState_n (e n d : Nat) (hn : n ≤ 32704) :
    ((memcmpWorstState e n d).regs 3).toNat = n := by
  simp [memEntry, regsOf_3]; omega

theorem memcmpCost_pos_le (n : Nat) (hn : n ≤ 2 ^ 32) : 0 < memcmpCost n ∧ memcmpCost n ≤ 2 ^ 64 := by
  simp only [memcmpCost, memOpCost, memOpBaseCost, cpiBytesPerUnit]
  split <;> (try split) <;> (try split) <;> omega

/-- A bound below `memcmpCost n` at the worst input fails, for a spec `sp` with
`memcmpSpec`'s hypotheses (`memcmpSpec` or `bcmpSpec`), from an exact-cost proof of the
class of `n`. -/
theorem memcmp_refute_worst {e lo hi d n : Nat} {sp : Spec} {bound' : State → Nat}
    (hx : Satisfies Builtins.Generated.program e (memcmpCuWorstSpec lo hi d))
    (hsp : ∀ s, memcmpSpec.pre s → sp.pre s) (hlo : lo ≤ n) (hhi : n ≤ hi) (hn : n ≤ 32)
    (hb : bound' (memcmpWorstState e n d) < memcmpCost n) :
    ¬ Satisfies Builtins.Generated.program e { sp with cuBound := bound' } := by
  have hpre := memcmpWorstState_pre (e := e) (d := d) (by omega : n ≤ 32704)
  have hr3 := memcmpWorstState_n e n d (by omega)
  have hc := memcmpCost_pos_le n (by omega)
  have hcu : (memcmpWorstState e n d).cu = 2 ^ 64 := rfl
  refine hx.refute_cu (memcmpWorstState e n d) (hsp _ hpre) ⟨hpre, ?_⟩ rfl (by simp [memEntry])
    ?_ ?_ (fun _ h => h) ?_
  · exact ⟨rfl, rfl, by omega, by omega, rfl, by simp [memEntry]⟩
  · show memcmpCost _ ≤ _
    rw [hr3, hcu]; exact hc.2
  · rw [hcu]; omega
  · rw [hr3]; exact hb

/-- `memcmp(p, p, n)` with `p` the start of a 4 GiB input region (the largest the v3
region table allows, `V3`), at entry `e`, with `2^64` CUs: an input for every length
`n ≤ 2^32`, which is every length the pre admits (`memcmpSpec_len_le`). On a real
cluster the input region holds the instruction's accounts (up to 10 MiB of data each). -/
abbrev memcmpBigState (e n : Nat) : State :=
  { memEntry e (2 ^ 64) 0x400000000 0x400000000 (BitVec.ofNat 64 n) 0 with regions := v3Regions (2 ^ 32) }

theorem memcmpBigState_pre {e n : Nat} (hn : n ≤ 2 ^ 32) : memcmpSpec.pre (memcmpBigState e n) := by
  simp only [memcmpSpec, V3, Readable, StackOk, offScratch_def, memEntry, regsOf_1, regsOf_2, regsOf_3, regsOf_10,
    accOk_v3Regions, mmStackStart, stackFrameSize]
  refine ⟨⟨2 ^ 32, Nat.le_refl _, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> omega

theorem memcmpBigState_n (e n : Nat) (hn : n ≤ 2 ^ 32) : ((memcmpBigState e n).regs 3).toNat = n := by
  simp [memEntry, regsOf_3]; omega

/-- Every length the pre admits is at most `2^32`: the ranges lie in one region, and the
largest (the input region) is at most 4 GiB (`V3`). -/
theorem memcmpSpec_len_le {s : State} (h : memcmpSpec.pre s) : (s.regs 3).toNat ≤ 2 ^ 32 := by
  obtain ⟨⟨len, hlen, hreg⟩, ha, -⟩ := h
  rcases ha with h0 | ha
  · omega
  · rw [hreg, accOk_v3Regions] at ha
    omega

/-- The same for `n = 0` and the syscall path, from `memcmpCuSpec` (any input), at
`memcmpBigState`. -/
theorem memcmp_refute_straight {e n : Nat} {sp : Spec} {bound' : State → Nat}
    (hx : Satisfies Builtins.Generated.program e memcmpCuSpec)
    (hsp : ∀ s, memcmpSpec.pre s → sp.pre s) (hn : 32 < n ∨ n = 0) (hn' : n ≤ 2 ^ 32)
    (hb : bound' (memcmpBigState e n) < memcmpCost n) :
    ¬ Satisfies Builtins.Generated.program e { sp with cuBound := bound' } := by
  have hpre := memcmpBigState_pre (e := e) hn'
  have hr3 := memcmpBigState_n e n hn'
  have hc := memcmpCost_pos_le n hn'
  have hcu : (memcmpBigState e n).cu = 2 ^ 64 := rfl
  refine hx.refute_cu (memcmpBigState e n) (hsp _ hpre) ⟨hpre, by rw [hr3]; omega, by simp [memEntry]⟩
    rfl (by simp [memEntry]) ?_ ?_ (fun _ h => h) ?_
  · show memcmpCost _ ≤ _
    rw [hr3, hcu]; exact hc.2
  · rw [hcu]; omega
  · rw [hr3]; exact hb

/-- `memcmpCost` with one CU less at `n = k` only. -/
def memcmpCostTightAt (k : Nat) (s : State) : Nat :=
  if (s.regs 3).toNat = k then memcmpCost k - 1 else memcmpCost (s.regs 3).toNat

def memcmpSpecTightAt (k : Nat) : Spec := { memcmpSpec with cuBound := memcmpCostTightAt k }

/-- The bound one lower at any `k ≤ 2^32` (every length the pre admits,
`memcmpSpec_len_le`) fails, given the exact-cost proofs of every path class at entry `e`
(shared with `bcmp`). -/
theorem memcmp_not_tight_at_of {e : Nat} {sp : Spec} (hsp : ∀ s, memcmpSpec.pre s → sp.pre s)
    (hs : Satisfies Builtins.Generated.program e memcmpCuSpec)
    (hb : ∀ n, 1 ≤ n → n ≤ 7 → Satisfies Builtins.Generated.program e (memcmpCuWorstSpec n n (n - 1)))
    (hw : ∀ k, 1 ≤ k → k ≤ 4 →
      Satisfies Builtins.Generated.program e (memcmpCuWorstSpec (8 * k) (min (8 * k + 7) 32) (8 * k - 1)))
    (k : Nat) (hk : k ≤ 2 ^ 32) :
    ¬ Satisfies Builtins.Generated.program e { sp with cuBound := memcmpCostTightAt k } := by
  by_cases h0 : 32 < k ∨ k = 0
  · refine memcmp_refute_straight hs hsp h0 hk ?_
    have := (memcmpCost_pos_le k hk).1
    simp only [memcmpCostTightAt, memcmpBigState_n e k hk, ↓reduceIte]
    omega
  have hlt : ∀ d, memcmpCostTightAt k (memcmpWorstState e k d) < memcmpCost k := fun d => by
    have := (memcmpCost_pos_le k hk).1
    simp only [memcmpCostTightAt, memcmpWorstState_n e k d (by omega), ↓reduceIte]
    omega
  by_cases h8 : k < 8
  · exact memcmp_refute_worst (hb k (by omega) (by omega)) hsp (Nat.le_refl _) (Nat.le_refl _) (by omega) (hlt _)
  · exact memcmp_refute_worst (hw (k / 8) (by omega) (by omega)) hsp (by omega) (by omega) (by omega) (hlt _)

/-- Every worst input of the byte loop (`1 ≤ n ≤ 7`) uses exactly `memcmpCost n` CUs. -/
theorem memcmp_cu_worst_byte (n : Nat) (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      (memcmpCuWorstSpec n n (n - 1)) := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @memcmp_cu_worst_byte1
  · exact @memcmp_cu_worst_byte2
  · exact @memcmp_cu_worst_byte3
  · exact @memcmp_cu_worst_byte4
  · exact @memcmp_cu_worst_byte5
  · exact @memcmp_cu_worst_byte6
  · exact @memcmp_cu_worst_byte7

/-- For `k = n / 8 = 1..4`, the worst input of the word loop uses exactly `memcmpCost n`
CUs for every `n` with `n / 8 = k` (`8 ≤ n ≤ 32`). -/
theorem memcmp_cu_worst_word (k : Nat) (h1 : 1 ≤ k) (h4 : k ≤ 4) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      (memcmpCuWorstSpec (8 * k) (min (8 * k + 7) 32) (8 * k - 1)) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
  · exact @memcmp_cu_worst_word1
  · exact @memcmp_cu_worst_word2
  · exact @memcmp_cu_worst_word3
  · exact @memcmp_cu_worst_word4

/-- `memcmpCost` is tight at every length `k ≤ 2^32`, i.e. every length the pre admits
(`memcmpSpec_len_le`): one CU less at `n = k` fails. -/
theorem memcmp_not_tight_at (k : Nat) (hk : k ≤ 2 ^ 32) :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) (memcmpSpecTightAt k) :=
  memcmp_not_tight_at_of (sp := memcmpSpec) (fun _ h => h) memcmp_cu_straight memcmp_cu_worst_byte
    memcmp_cu_worst_word k hk

/-- The word loop's bound one lower (`memcmpSpecTightWord`) fails, at `n = 8`. -/
theorem memcmp_not_tight_word :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightWord :=
  memcmp_refute_worst (n := 8) memcmp_cu_worst_word1 (fun _ h => h) (by decide) (by decide) (by decide)
    (by simp only [memcmpWorstState_n _ 8 7 (by decide)]; decide)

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
