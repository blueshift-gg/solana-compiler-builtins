import Builtins.Mem.Memcmp
import Builtins.Mem.Bcmp.WordEq
import Builtins.Mem.Bcmp.WordNe

/-!
# `bcmp` (`src/mem/bcmp.rs`)

`bcmp` calls `memcmp`, which is inlined: its 83 slots from its entry are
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

def bcmpSpec : Spec :=
  { memcmpSpec with
    post := fun s s' => memcmpSpec.post s s' ∧
      ((s'.regs 0).setWidth 32 = 0 ↔ PrefixEq s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat) }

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

theorem bcmp_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) bcmpSpec := by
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

/-! ## No vacuity

As for `memcmp` (`Builtins/Mem/Memcmp.lean`), at `bcmp`'s entry: the result plus one, and
one CU less for `n = 0`, the syscall path and the byte loop at `n = 1` are refuted from
the run. The word loop's bound is checked only syntactically, in `Memcmp.lean` (same body). -/

set_option maxHeartbeats 20000000 in
theorem bcmp_cu_straight :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCuSpec := by
  memcmp_cu_tac ((Builtins.Generated.entry "bcmp").getD 0)

set_option maxHeartbeats 20000000 in
theorem bcmp_cu_byte1 :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCu1Spec := by
  memcmp_cu1_tac

theorem bcmp_not_wrong_post :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with post := fun s s' => memcmpPostPlusOne s s' ∧
        ((s'.regs 0).setWidth 32 = 0 ↔ PrefixEq s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat) } :=
  bcmp_verified.sat.refute_post (memcmpWitness _ 2 0) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, SlotFree]) rfl
    (by simp [memEntry]) (by mem_feasible [bcmpSpec, memcmpSpec, memcmpCost]) fun s' h h' => by
      simp only [bcmpSpec, memcmpSpec, memcmpPostPlusOne] at h h'
      exact ofInt32_ne_succ _ (h.1.symm.trans h'.1)

theorem bcmp_not_tight_zero :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightZero.cuBound } :=
  bcmp_cu_straight.refute_cu (memcmpWitness _ 0 0) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, SlotFree])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, SlotFree], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightZero]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightZero])

theorem bcmp_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightSys.cuBound } :=
  bcmp_cu_straight.refute_cu (memcmpWitness _ 33 0) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, SlotFree])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, SlotFree], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightSys, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightSys])

theorem bcmp_not_tight_byte :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightByte.cuBound } :=
  bcmp_cu_byte1.refute_cu (memcmpWitness _ 1 1) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, SlotFree])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, SlotFree], by mem_feasible [], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCu1Spec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightByte, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpSpecTightByte])

end Builtins.Mem
