import Builtins.Mem.Memcmp
import Builtins.Mem.Bcmp.WordEq
import Builtins.Mem.Bcmp.WordNe
import Builtins.Mem.Bcmp.WorstByte
import Builtins.Mem.Bcmp.WorstWord
import Builtins.Mem.Bcmp.WorstWord4
import Builtins.Mem.Bcmp.Spec
import Builtins.Correct

/-!
# `bcmp` (`src/mem/bcmp.rs`)

`bcmp` and `memcmp` both inline `memcmp`'s body (`compare` in `src/mem/memcmp.rs`;
`memcmp` itself is `#[inline(never)]`): its 83 slots from its entry are
byte-identical to `memcmp`'s (checked below; the jumps are relative and the syscall is
called by hash), so the proof scripts of `memcmpSpec` run unchanged at the other
entry. `bcmpSpec` adds what callers of `bcmp` use: the `i32`
result is zero exactly when the ranges are equal.

The CFG, cut points, invariants and CU bound are those of `Builtins/Mem/Memcmp/Annot.lean`,
and so are the no-vacuity checks (below), run at `bcmp`'s entry.
-/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

-- Both entries exist, and the bodies of `bcmp` and `memcmp` are the same 83
-- instructions.
#guard (Builtins.Generated.entry "bcmp").isSome && (Builtins.Generated.entry "memcmp").isSome
#guard (List.range (83 * 8)).all fun i =>
  byteAt Builtins.Generated.text (8 * (Builtins.Generated.entry "bcmp").getD 0 + i) ==
    byteAt Builtins.Generated.text (8 * (Builtins.Generated.entry "memcmp").getD 0 + i)

section
-- At most 250k heartbeats each (Lean 4.36); the cap leaves 4x headroom.
set_option maxHeartbeats 1000000

theorem bcmp_vc_entry :
    EntryVC Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpSpec
      (memcmpAnnot ((Builtins.Generated.entry "bcmp").getD 0)) := by
  memcmp_run
  memcmp_entry_tac

theorem bcmp_vc_byte :
    CutVC Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpSpec
      (memcmpAnnot ((Builtins.Generated.entry "bcmp").getD 0))
      ((Builtins.Generated.entry "bcmp").getD 0 + 65) := by
  memcmp_run
  memcmp_byte_tac

end

/-- The `memcmp` body at `bcmp`'s entry meets `memcmpSpec` (the word loop's obligation
is in `Bcmp/WordEq.lean` and `Bcmp/WordNe.lean`). -/
theorem bcmp_sat_memcmp :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpSpec :=
  vcgen_sound_split (by simp only [CutsAnnotated, memcmpAnnot]; decide) @bcmp_vc_entry
    ⟨@CutVC.of_cases _ _ _ _ _ WordsEq @bcmp_vc_word_eq @bcmp_vc_word_ne, @bcmp_vc_byte⟩

/-- The semantics of `bcmp`, the same for every build: `bcmpSpec` without its bound
(`Builtins/Correct.lean`). -/
def bcmpSem : SemSpec := bcmpSpec.sem

theorem bcmp_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      (bcmpSem.withBound bcmpSpec.cuBound) := by
  show Verified _ _ bcmpSpec
  refine ⟨?_, memcmp_feasible _, fun _ _ => rfl⟩
  refine bcmp_sat_memcmp.mono (fun _ h => h) ?_ (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  intro s s' _ h
  refine ⟨h, ?_⟩
  rw [← memcmpResult_eq_zero_iff]
  have ht := memcmp_toInt h
  constructor
  · intro h0; rw [h0] at ht; simpa using ht.symm
  · intro h0
    rw [h0] at ht
    exact BitVec.eq_of_toInt_eq (by simpa using ht)

/-- Every build of `bcmp` must meet `bcmpSem`: this one does (within the harness bound). -/
theorem bcmp_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) bcmpSem :=
  bcmp_verified.correct

/-! ## No vacuity

As for `memcmp` (`Builtins/Mem/Memcmp.lean`), at `bcmp`'s entry, from the run: the result
plus one, and the CU bound one lower at every length `k ≤ 2^32`, every length the pre admits (`bcmp_not_tight_at`,
from `bcmp_cu_straight` for `n = 0` and `n > 32`, `bcmp_cu_worst_byte` for `1 ≤ n ≤ 7`
and `bcmp_cu_worst_word` for `8 ≤ n ≤ 32`, proved in `Bcmp/Worst*.lean` with the scripts
of `Memcmp/Worst.lean`). The class checks `bcmp_not_tight_zero`, `_sys`, `_byte` and
`_word` are the earlier, more specific form. -/

set_option maxHeartbeats 20000000 in
theorem bcmp_cu_straight :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCuSpec := by
  memcmp_cu_tac ((Builtins.Generated.entry "bcmp").getD 0)

set_option maxHeartbeats 20000000 in
theorem bcmp_cu_byte1 :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCu1Spec := by
  memcmp_cu1_tac

theorem bcmp_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSem with post := fun s s' => memcmpPostPlusOne s s' ∧
        ((s'.regs 0).setWidth 32 = 0 ↔ PrefixEq s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat) } :=
  have hp : bcmpSpec.pre (memcmpWitness ((Builtins.Generated.entry "bcmp").getD 0) 2 0) := by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def]
  Correct.refute_post (sp := bcmpSpec) bcmp_verified.sat bcmp_verified.cuIndep (memcmpWitness _ 2 0)
    (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      simp only [bcmpSpec, memcmpSpec, memcmpPostPlusOne] at h h'
      exact ofInt32_ne_succ _ (h.1.symm.trans h'.1)

theorem bcmp_not_tight_zero :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightZero.cuBound } :=
  bcmp_cu_straight.refute_cu (memcmpWitness _ 0 0) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightZero]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightZero])

theorem bcmp_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightSys.cuBound } :=
  bcmp_cu_straight.refute_cu (memcmpWitness _ 33 0) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightSys, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightSys])

theorem bcmp_not_tight_byte :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightByte.cuBound } :=
  bcmp_cu_byte1.refute_cu (memcmpWitness _ 1 1) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCu1Spec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightByte, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpSpecTightByte])

theorem bcmp_not_tight_word :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightWord.cuBound } :=
  memcmp_refute_worst (n := 8) bcmp_cu_worst_word1 (fun _ h => h) (by decide) (by decide) (by decide)
    (by simp only [memcmpSpecTightWord, memcmpWorstState_n _ 8 7 (by decide)]; decide)

/-- Every worst input of the byte loop (`1 ≤ n ≤ 7`) uses exactly `memcmpCost n` CUs. -/
theorem bcmp_cu_worst_byte (n : Nat) (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      (memcmpCuWorstSpec n n (n - 1)) := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact @bcmp_cu_worst_byte1
  · exact @bcmp_cu_worst_byte2
  · exact @bcmp_cu_worst_byte3
  · exact @bcmp_cu_worst_byte4
  · exact @bcmp_cu_worst_byte5
  · exact @bcmp_cu_worst_byte6
  · exact @bcmp_cu_worst_byte7

/-- For `k = n / 8 = 1..4`, the worst input of the word loop uses exactly `memcmpCost n`
CUs for every `n` with `n / 8 = k` (`8 ≤ n ≤ 32`). -/
theorem bcmp_cu_worst_word (k : Nat) (h1 : 1 ≤ k) (h4 : k ≤ 4) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      (memcmpCuWorstSpec (8 * k) (min (8 * k + 7) 32) (8 * k - 1)) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
  · exact @bcmp_cu_worst_word1
  · exact @bcmp_cu_worst_word2
  · exact @bcmp_cu_worst_word3
  · exact @bcmp_cu_worst_word4

/-- `memcmpCost` is tight for `bcmp` at every length `k ≤ 2^32` (every length the pre admits): one CU less at `n = k`
fails. -/
theorem bcmp_not_tight_at (k : Nat) (hk : k ≤ 2 ^ 32) :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpCostTightAt k } :=
  memcmp_not_tight_at_of (sp := bcmpSpec) (fun _ h => h) bcmp_cu_straight bcmp_cu_worst_byte bcmp_cu_worst_word k hk

end Builtins.Mem
