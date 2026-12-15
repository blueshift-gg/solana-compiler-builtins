import Builtins.Mem.Memcmp.General
import Builtins.Generated.Code.Bcmp
import Builtins.Mem.Bcmp.Spec
import Builtins.Correct

/-!
# `bcmp` (`src/mem/bcmp.rs`)

`bcmp` and `memcmp` both inline `memcmp`'s body (`compare` in `src/mem/memcmp.rs`;
`memcmp` itself is `#[inline(never)]`): the code of `bcmp` is the code of `memcmp`, byte for
byte (`bcmp_code`; the jumps are relative and the syscall is called by hash). So a program
that holds `bcmp`'s code holds `memcmp`'s (`bcmp_contains_memcmp`), and every theorem of
`Builtins/Mem/Memcmp/General.lean` (proved once, on the code alone) holds at `bcmp`'s entry.
`bcmpSpec` adds what callers of `bcmp` use: the `i32` result is zero exactly when the ranges
are equal.

The CFG, cut points, invariants and CU bound are those of `Builtins/Mem/Memcmp/Annot.lean`,
and so are the no-vacuity checks (below). Every theorem here is about any program `p` that
holds the code from a slot `e` (`Contains p e Generated.Code.bcmp`); `Builtins/Mem/Bcmp.lean`
states them for the harness at its entry.
-/

namespace Builtins.Mem

open Sbpf

/-- The code of `bcmp` is the code of `memcmp`. -/
theorem bcmp_code : Generated.Code.bcmp = Generated.Code.memcmp := rfl

/-- A program that holds `bcmp`'s code holds `memcmp`'s. -/
theorem bcmp_contains_memcmp {p : Program} {e : Nat} (h : Contains p e Generated.Code.bcmp) :
    Contains p e Generated.Code.memcmp :=
  bcmp_code ▸ h

/-- The `memcmp` body at `bcmp`'s entry meets `memcmpSpec`. -/
theorem bcmp_sat_memcmp_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    Satisfies p e memcmpSpec :=
  memcmp_sat_at p e (bcmp_contains_memcmp h)

/-- The semantics of `bcmp`, the same for every build: `bcmpSpec` without its bound
(`Builtins/Correct.lean`). -/
def bcmpSem : SemSpec := bcmpSpec.sem

theorem bcmp_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    Verified p e (bcmpSem.withBound bcmpSpec.cuBound) := by
  show Verified _ _ bcmpSpec
  refine ⟨?_, memcmp_feasible p e, fun _ _ => rfl⟩
  refine (bcmp_sat_memcmp_at p e h).mono (fun _ h => h) ?_ (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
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
theorem bcmp_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    Correct p e bcmpSem :=
  (bcmp_verified_at p e h).correct

/-- The straight-line paths, `n = 0` and the syscall path `n > 32`, take exactly
`memcmpCost n` CUs. -/
theorem bcmp_cu_straight_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    Satisfies p e memcmpCuSpec :=
  memcmp_cu_straight_at p e (bcmp_contains_memcmp h)

/-- The byte loop for `n = 1` with differing bytes takes 19 CUs. -/
theorem bcmp_cu_byte1_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    Satisfies p e memcmpCu1Spec :=
  memcmp_cu_byte1_at p e (bcmp_contains_memcmp h)

/-! ## No vacuity

As for `memcmp` (`Builtins/Mem/Memcmp/General.lean`), at `bcmp`'s entry, from the run: the
result plus one, and the CU bound one lower at every length `k ≤ 2^32`, every length the pre
admits (`bcmp_not_tight_at_at`, from `bcmp_cu_straight_at` for `n = 0` and `n > 32`,
`bcmp_cu_worst_byte_at` for `1 ≤ n ≤ 7` and `bcmp_cu_worst_word_at` for `8 ≤ n ≤ 32`, which
are `memcmp`'s). The class checks `bcmp_not_tight_zero_at`, `_sys_at`, `_byte_at` and
`_word_at` are the earlier, more specific form. -/

theorem bcmp_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    ¬ Correct p e
      { bcmpSem with post := fun s s' => memcmpPostPlusOne s s' ∧
        ((s'.regs 0).setWidth 32 = 0 ↔ PrefixEq s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat) } :=
  have hp : bcmpSpec.pre (memcmpWitness e 2 0) := by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def]
  Correct.refute_post (sp := bcmpSpec) (bcmp_verified_at p e h).sat (bcmp_verified_at p e h).cuIndep
    (memcmpWitness e 2 0)
    (fun _ => hp) (fun _ => hp) rfl (by simp [memEntry]) fun _ s' h h' => by
      simp only [bcmpSpec, memcmpSpec, memcmpPostPlusOne] at h h'
      exact ofInt32_ne_succ _ (h.1.symm.trans h'.1)

theorem bcmp_not_tight_zero_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    ¬ Satisfies p e { bcmpSpec with cuBound := memcmpSpecTightZero.cuBound } :=
  (bcmp_cu_straight_at p e h).refute_cu (memcmpWitness e 0 0) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightZero]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightZero])

theorem bcmp_not_tight_sys_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    ¬ Satisfies p e { bcmpSpec with cuBound := memcmpSpecTightSys.cuBound } :=
  (bcmp_cu_straight_at p e h).refute_cu (memcmpWitness e 33 0) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCuSpec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightSys, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpCost, memcmpSpecTightSys])

theorem bcmp_not_tight_byte_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    ¬ Satisfies p e { bcmpSpec with cuBound := memcmpSpecTightByte.cuBound } :=
  (bcmp_cu_byte1_at p e h).refute_cu (memcmpWitness e 1 1) (by mem_feasible [bcmpSpec, memcmpSpec, V3, StackOk, offScratch_def])
    ⟨by mem_feasible [memcmpSpec, V3, StackOk, offScratch_def], by mem_feasible [], by mem_feasible [], by mem_feasible []⟩ rfl
    (by mem_feasible []) (by mem_feasible [memcmpCu1Spec, memcmpSpec, memcmpCost])
    (by mem_feasible [memcmpSpecTightByte, memcmpCost]) (fun _ h => h) (by mem_feasible [memcmpSpecTightByte])

theorem bcmp_not_tight_word_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) :
    ¬ Satisfies p e { bcmpSpec with cuBound := memcmpSpecTightWord.cuBound } :=
  memcmp_refute_worst (n := 8)
    (memcmp_cu_worst_word1.at_leaf memcmp_leaf (bcmp_contains_memcmp h) (by pc_free)) (fun _ h => h) (by decide) (by decide) (by decide)
    (by simp only [memcmpSpecTightWord, memcmpWorstState_n _ 8 7 (by decide)]; decide)

/-- Every worst input of the byte loop (`1 ≤ n ≤ 7`) uses exactly `memcmpCost n` CUs. -/
theorem bcmp_cu_worst_byte_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) (n : Nat) (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    Satisfies p e (memcmpCuWorstSpec n n (n - 1)) :=
  memcmp_cu_worst_byte_at p e (bcmp_contains_memcmp h) n h1 h7

/-- For `k = n / 8 = 1..4`, the worst input of the word loop uses exactly `memcmpCost n`
CUs for every `n` with `n / 8 = k` (`8 ≤ n ≤ 32`). -/
theorem bcmp_cu_worst_word_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) (k : Nat) (h1 : 1 ≤ k) (h4 : k ≤ 4) :
    Satisfies p e (memcmpCuWorstSpec (8 * k) (min (8 * k + 7) 32) (8 * k - 1)) :=
  memcmp_cu_worst_word_at p e (bcmp_contains_memcmp h) k h1 h4

/-- `memcmpCost` is tight for `bcmp` at every length `k ≤ 2^32` (every length the pre admits): one CU less at `n = k`
fails. -/
theorem bcmp_not_tight_at_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.bcmp) (k : Nat) (hk : k ≤ 2 ^ 32) :
    ¬ Satisfies p e { bcmpSpec with cuBound := memcmpCostTightAt k } :=
  memcmp_not_tight_at_of (sp := bcmpSpec) (fun _ h => h) (bcmp_cu_straight_at p e h)
    (bcmp_cu_worst_byte_at p e h) (bcmp_cu_worst_word_at p e h) k hk

end Builtins.Mem
