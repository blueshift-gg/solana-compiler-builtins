import Builtins.Umodti3.Annot

/-! # `__umodti3`: the 33-bit quotient path

Obligations of `Umodti3.ann` (`Builtins/Umodti3/Annot.lean`), one theorem each, assembled
in `Builtins/Umodti3.lean`. -/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Umodti3

-- Each obligation needs at most 250k heartbeats (Lean 4.36); the cap leaves 4x headroom,
-- so that a toolchain or tactic regression fails fast instead of hanging. One proof at a
-- time (no parallel elaboration), to bound the memory.
set_option maxHeartbeats 1000000
set_option Elab.async false

-- cut point e + 178
theorem vc_178 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 178) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq, W_eq]
    by_cases hc : Close s0
    · simp only [hc, ↓reduceIte]
      have hW : 0 < 2 ^ (64 - (s.regs 0).toNat) := Nat.two_pow_pos _
      have hD : 0 < Dv s0 := Dv_pos ‹_›
      have h3 := close_div_le hc ‹_›
      first
        | (have h1 := q33_close (N := Nv s0) (D := Dv s0) hW (by with_reducible assumption)
             (by with_reducible assumption) (by with_reducible assumption) (by bv_nat; omega) hD
             (Builtins.Div64.q33_le hW (by with_reducible assumption) (by with_reducible assumption)
               (by with_reducible assumption) (BitVec.isLt _) (by bv_nat; omega)) h3
           generalize Nv s0 / Dv s0 = A at *
           generalize (s.regs 6).toNat / (((s.regs 7).toNat + 1) % 18446744073709551616) = B at *
           omega)
        | (have h1 := q33_close_max (N := Nv s0) (D := Dv s0) hW (by with_reducible assumption)
             (by with_reducible assumption) (by first | rfl | decide) (BitVec.isLt _) hD
           generalize Nv s0 / Dv s0 = A at *
           omega)
    · simp only [hc, ↓reduceIte]
      generalize Nv s0 / Dv s0 = A at *
      generalize (s.regs 6).toNat / (((s.regs 7).toNat + 1) % 18446744073709551616) = B at *
      omega)
  all_goals (
    have hW : 0 < 2 ^ (64 - (s.regs 0).toNat) := Nat.two_pow_pos _
    have hD : 0 < Dv s0 := Dv_pos ‹_›
    first
      | safe exact Builtins.Div64.q33_le hW (by with_reducible assumption) (by with_reducible assumption)
          (by with_reducible assumption) (BitVec.isLt _) (by bv_nat; omega)
      | safe exact Builtins.Div64.q33_ge hW (by with_reducible assumption) (by with_reducible assumption)
          (by with_reducible assumption) (BitVec.isLt _) (by bv_nat; omega) hD
      | safe exact Builtins.Div64.q33_max_le hW (by with_reducible assumption)
          (by with_reducible assumption) (by first | rfl | decide) (BitVec.isLt _) hD)

-- cut point e + 183
theorem vc_183 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 183) := by
  vc_goal [spec, ann]
  div_cut [R128]
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have hle : (s.regs 0).toNat * Dv s0 ≤ Nv s0 := by with_reducible assumption
    have hq4 : Nv s0 / Dv s0 ≤ (s.regs 0).toNat + 4 := by with_reducible assumption
    have hP := mul64_dv s0 _ (BitVec.isLt _) hle
    simp only [cuv_eq]
    rw [hP, sub_mul_div']
    clear_all
    generalize Nv s0 / Dv s0 = A at *
    omega)
  all_goals (
    have hle : (s.regs 0).toNat * Dv s0 ≤ Nv s0 := by with_reducible assumption
    have hP := mul64_dv s0 _ (BitVec.isLt _) hle
    have hD : 0 < Dv s0 := Dv_pos ‹_›
    first
      | (rw [hP]; exact hle)
      | (rw [hP]; exact Nat.mul_mod_left _ _)
      | (rw [hP]; exact lt_of_div_le hD (by with_reducible assumption)))

-- cut point e + 223
theorem vc_223 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 223) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have hPle : R128 (s.regs 6) (s.regs 7) ≤ Nv s0 := by with_reducible assumption
    have hPlt : Nv s0 < R128 (s.regs 6) (s.regs 7) + 5 * Dv s0 := by with_reducible assumption
    have hD : 0 < Dv s0 := Dv_pos (by with_reducible assumption)
    have h4 := div_le_of_lt_mul (k := 4) (R := Nv s0 - R128 (s.regs 6) (s.regs 7)) (D := Dv s0) (by omega)
    simp only [cuv_eq, RCost]
    first
      | have hB := borrow_one (BitVec.lt_def.mp (by with_reducible assumption : s0.regs 1 < s.regs 7))
      | have hB := borrow_zero (BitVec.le_def.mp (by with_reducible assumption : s.regs 7 ≤ s0.regs 1))
    first
      | have hR := R128_sub0 (nh := s0.regs 2) (ph := s.regs 6) hB hPle
      | have hR := R128_sub (nh := s0.regs 2) (ph := s.regs 6) hB hPle
    rw [R128_nv] at hR
    try rw [hR]
    first
      | (revert h4; clear_all; intros
         generalize (Nv s0 - R128 (s.regs 6) (s.regs 7)) / Dv s0 = C at *
         omega)
      | (have h1 : (Nv s0 - R128 (s.regs 6) (s.regs 7)) / Dv s0 ≤ 1 := by
           rcases div_le_or (Nv s0 - R128 (s.regs 6) (s.regs 7)) (Dv s0) 1 hD with h | h
           · exact h
           exfalso
           have h2 : Nv s0 - R128 (s.regs 6) (s.regs 7) < 2 * Dv s0 := by
             rw [← hR]
             first
               | exact R128_lt2 (by with_reducible assumption) (by with_reducible assumption)
               | exact R128_lt2 (by with_reducible assumption) (by with_reducible assumption : _ = _).symm
           omega
         revert h4 h1; clear_all; intros
         generalize (Nv s0 - R128 (s.regs 6) (s.regs 7)) / Dv s0 = C at *
         omega))
  all_goals (
    have hPle : R128 (s.regs 6) (s.regs 7) ≤ Nv s0 := by with_reducible assumption
    have hPlt : Nv s0 < R128 (s.regs 6) (s.regs 7) + 5 * Dv s0 := by with_reducible assumption
    have hPD : R128 (s.regs 6) (s.regs 7) % Dv s0 = 0 := by with_reducible assumption
    have hD : 0 < Dv s0 := Dv_pos (by with_reducible assumption)
    first
      | (have hB := borrow_one (BitVec.lt_def.mp (by with_reducible assumption : s0.regs 1 < s.regs 7))
         have hR := R128_sub (nh := s0.regs 2) (ph := s.regs 6) hB hPle
         rw [R128_nv] at hR)
      | (have hB := borrow_zero (BitVec.le_def.mp (by with_reducible assumption : s.regs 7 ≤ s0.regs 1))
         have hR := R128_sub0 (nh := s0.regs 2) (ph := s.regs 6) hB hPle
         rw [R128_nv] at hR))
  all_goals try (rw [hR]; exact sub_mod_of_dvd hPD hPle)
  all_goals try (rw [hR]; omega)
  all_goals try (rw [hR]; have := div_le_of_lt_mul (k := 4) (R := Nv s0 - R128 (s.regs 6) (s.regs 7)) (D := Dv s0) (by omega); omega)
  all_goals try (rw [← R128_dv]
                 first
                   | exact R128_ge_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
                   | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
                   | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩))
  all_goals try (first
      | ((with_reducible refine umod_post_rem s0 hB hPD hPle ?_)
         suffices hs : Nv s0 - R128 (s.regs 6) (s.regs 7) < Dv s0 by omega
         rw [← hR, ← R128_dv]
         first
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (by with_reducible assumption)))
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (fun h => (by with_reducible assumption : ¬ _ = _) h.symm)))
           | exact R128_lt_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
           | exact R128_lt_of (Or.inr ⟨by with_reducible assumption, BitVec.lt_def.mp (by with_reducible assumption)⟩)
           | exact R128_lt_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.lt_def.mp (by with_reducible assumption)⟩)
      )
      | ((with_reducible refine umod_post_rem0 s0 hB hPD hPle ?_)
         suffices hs : Nv s0 - R128 (s.regs 6) (s.regs 7) < Dv s0 by omega
         rw [← hR, ← R128_dv]
         first
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (by with_reducible assumption)))
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (fun h => (by with_reducible assumption : ¬ _ = _) h.symm)))
           | exact R128_lt_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
           | exact R128_lt_of (Or.inr ⟨by with_reducible assumption, BitVec.lt_def.mp (by with_reducible assumption)⟩)
           | exact R128_lt_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.lt_def.mp (by with_reducible assumption)⟩)
      ))

-- cut point e + 236
theorem vc_236 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 236) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have hRge : Dv s0 ≤ R128 (s.regs 9) (s.regs 1) := by with_reducible assumption
    have hD : 0 < Dv s0 := Dv_pos (by with_reducible assumption)
    have hq := Nat.div_eq_sub_div hD hRge
    have hc1 := Nat.div_pos hRge hD
    simp only [cuv_eq, RCost]
    first
      | (revert hc1; clear_all; intros
         generalize R128 (s.regs 9) (s.regs 1) / Dv s0 = C at *
         omega)
      | (first
          | have hB := borrow_one (BitVec.lt_def.mp (by with_reducible assumption : s.regs 1 < s0.regs 3))
          | have hB := borrow_zero (BitVec.le_def.mp (by with_reducible assumption : s0.regs 3 ≤ s.regs 1))
         first
          | have hR := R128_sub0 (nh := s.regs 9) (nl := s.regs 1) (ph := s0.regs 4) hB (by rw [R128_dv]; exact hRge)
          | have hR := R128_sub (nh := s.regs 9) (nl := s.regs 1) (ph := s0.regs 4) hB (by rw [R128_dv]; exact hRge)
         rw [R128_dv] at hR
         rw [hR]
         first
           | (revert hq hc1; clear_all; intros
              generalize R128 (s.regs 9) (s.regs 1) / Dv s0 = C at *
              generalize (R128 (s.regs 9) (s.regs 1) - Dv s0) / Dv s0 = C' at *
              omega)
           | (have hv : (R128 (s.regs 9) (s.regs 1) - Dv s0) / Dv s0 = 1 := by
                have h2 : R128 (s.regs 9) (s.regs 1) - Dv s0 < 2 * Dv s0 := by
                  rw [← hR]
                  first
                    | exact R128_lt2 (by with_reducible assumption) (by with_reducible assumption)
                    | exact R128_lt2 (by with_reducible assumption) (by with_reducible assumption : _ = _).symm
                have h1 : Dv s0 ≤ R128 (s.regs 9) (s.regs 1) - Dv s0 := by
                  rw [← hR, ← R128_dv]
                  first
                    | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
                    | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩)
                have := (Nat.div_lt_iff_lt_mul hD (y := 2)).mpr h2
                have := (Nat.le_div_iff_mul_le hD).mpr
                  (show 1 * Dv s0 ≤ R128 (s.regs 9) (s.regs 1) - Dv s0 by rw [Nat.one_mul]; exact h1)
                omega
              revert hq hc1 hv; clear_all; intros
              generalize R128 (s.regs 9) (s.regs 1) / Dv s0 = C at *
              generalize (R128 (s.regs 9) (s.regs 1) - Dv s0) / Dv s0 = C' at *
              omega)))
  all_goals (
    have hRm : R128 (s.regs 9) (s.regs 1) % Dv s0 = Nv s0 % Dv s0 := by with_reducible assumption
    have hRge : Dv s0 ≤ R128 (s.regs 9) (s.regs 1) := by with_reducible assumption
    have hRlt : R128 (s.regs 9) (s.regs 1) < 5 * Dv s0 := by with_reducible assumption
    have hD : 0 < Dv s0 := Dv_pos (by with_reducible assumption)
    have hq := Nat.div_eq_sub_div hD hRge
    have hq1 := Nat.div_pos hRge hD
    have key : ∀ {A B : BitVec 64}, R128 A B = R128 (s.regs 9) (s.regs 1) - Dv s0 →
        R128 A B < Dv s0 → R128 A B = Nv s0 % Dv s0 := by
      intro A B h1 h2
      rw [← Nat.mod_eq_of_lt h2, h1, ← hRm]; exact (Nat.mod_eq_sub_mod hRge).symm
    first
      | omega
      | (first
          | have hB := borrow_one (BitVec.lt_def.mp (by with_reducible assumption : s.regs 1 < s0.regs 3))
          | have hB := borrow_zero (BitVec.le_def.mp (by with_reducible assumption : s0.regs 3 ≤ s.regs 1))
         first
           | (have hR := R128_sub (nh := s.regs 9) (nl := s.regs 1) (ph := s0.regs 4) hB (by rw [R128_dv]; exact hRge)
              rw [R128_dv] at hR
              first
                | (rw [hR, ← hRm]; exact (Nat.mod_eq_sub_mod hRge).symm)
                | (rw [hR]; omega)
                | safe ((with_reducible refine umod_post s0 ?_)
                        change R128 _ _ = _
                        refine key hR ?_
                        rw [← R128_dv]
                        first
                          | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (by with_reducible assumption)))
                          | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (fun h => (by with_reducible assumption : ¬ _ = _) h.symm)))
                          | exact R128_lt_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
                          | exact R128_lt_of (Or.inr ⟨by with_reducible assumption, BitVec.lt_def.mp (by with_reducible assumption)⟩)
                          | exact R128_lt_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.lt_def.mp (by with_reducible assumption)⟩)
                       )
                | (rw [← R128_dv]
                   first
                     | exact R128_ge_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
                     | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
                     | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩)
                  ))
           | (have hR := R128_sub0 (nh := s.regs 9) (nl := s.regs 1) (ph := s0.regs 4) hB (by rw [R128_dv]; exact hRge)
              rw [R128_dv] at hR
              first
                | (rw [hR, ← hRm]; exact (Nat.mod_eq_sub_mod hRge).symm)
                | (rw [hR]; omega)
                | safe ((with_reducible refine umod_post s0 ?_)
                        change R128 _ _ = _
                        refine key hR ?_
                        rw [← R128_dv]
                        first
                          | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (by with_reducible assumption)))
                          | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (fun h => (by with_reducible assumption : ¬ _ = _) h.symm)))
                          | exact R128_lt_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
                          | exact R128_lt_of (Or.inr ⟨by with_reducible assumption, BitVec.lt_def.mp (by with_reducible assumption)⟩)
                          | exact R128_lt_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.lt_def.mp (by with_reducible assumption)⟩)
                       )
                | (rw [← R128_dv]
                   first
                     | exact R128_ge_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
                     | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
                     | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩)
                  ))))

end Builtins.Umodti3
