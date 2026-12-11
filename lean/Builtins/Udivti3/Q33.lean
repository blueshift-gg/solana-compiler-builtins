import Builtins.Udivti3.Annot

/-! # `__udivti3`: the 33-bit quotient path

Obligations of `Udivti3.ann` (`Builtins/Udivti3/Annot.lean`), one theorem each, assembled
in `Builtins/Udivti3.lean`. -/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Udivti3

-- Each obligation needs at most 250k heartbeats (Lean 4.36); the cap leaves 4x headroom,
-- so that a toolchain or tactic regression fails fast instead of hanging. One proof at a
-- time (no parallel elaboration), to bound the memory.
set_option maxHeartbeats 1000000
set_option Elab.async false

-- cut point e + 173
theorem vc_173 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 173) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq, W_eq]
    by_cases hc : Close s0
    · simp only [hc, ↓reduceIte]
      have hW : 0 < 2 ^ (64 - (s.regs 3).toNat) := Nat.two_pow_pos _
      have hD : 0 < Dv s0 := Dv_pos ‹_›
      have h3 := close_div_le hc ‹_›
      first
        | (have h1 := q33_close (N := Nv s0) (D := Dv s0) hW (by with_reducible assumption) (by with_reducible assumption)
             (by with_reducible assumption) (by bv_nat; omega) hD
             (Builtins.Div64.q33_le hW (by with_reducible assumption) (by with_reducible assumption)
               (by with_reducible assumption) (BitVec.isLt _) (by bv_nat; omega)) h3
           generalize Nv s0 / Dv s0 = A at *
           generalize (s.regs 6).toNat / (((s.regs 8).toNat + 1) % 18446744073709551616) = B at *
           omega)
        | (have h1 := q33_close_max (N := Nv s0) (D := Dv s0) hW (by with_reducible assumption) (by with_reducible assumption)
             (by first | rfl | decide) (BitVec.isLt _) hD
           generalize Nv s0 / Dv s0 = A at *
           omega)
    · simp only [hc, ↓reduceIte]
      generalize Nv s0 / Dv s0 = A at *
      generalize (s.regs 6).toNat / (((s.regs 8).toNat + 1) % 18446744073709551616) = B at *
      omega)
  all_goals (
    have hW : 0 < 2 ^ (64 - (s.regs 3).toNat) := Nat.two_pow_pos _
    have hD : 0 < Dv s0 := Dv_pos ‹_›
    first
      | safe exact Builtins.Div64.q33_le hW (by with_reducible assumption) (by with_reducible assumption)
          (by with_reducible assumption) (BitVec.isLt _) (by bv_nat; omega)
      | safe exact Builtins.Div64.q33_ge hW (by with_reducible assumption) (by with_reducible assumption)
          (by with_reducible assumption) (BitVec.isLt _) (by bv_nat; omega) hD
      | safe exact Builtins.Div64.q33_max_le hW (by with_reducible assumption)
          (by with_reducible assumption) (by first | rfl | decide) (BitVec.isLt _) hD)

-- cut point e + 178
theorem vc_178 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 178) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals exact mul64_dv s0 _ (BitVec.isLt _) (by with_reducible assumption)

-- cut point e + 220
theorem vc_220 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 220) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have hDv := Dv_eq s0
    have hDp : 0 < Dv s0 := Dv_pos ‹_›
    have hle : (s.regs 0).toNat * Dv s0 ≤ Nv s0 := by with_reducible assumption
    have hq4 : Nv s0 / Dv s0 ≤ (s.regs 0).toNat + 4 := by with_reducible assumption
    have hge : (s.regs 0).toNat ≤ Nv s0 / Dv s0 := (Nat.le_div_iff_mul_le hDp).mpr hle
    simp only [cuv_eq, RCost]
    try rw [nneg _ (BitVec.isLt _)]
    first
      | (revert hq4 hge; clear_all; intros; generalize Nv s0 / Dv s0 = A at *; omega)
      | (have h1 : Nv s0 / Dv s0 ≤ (s.regs 0).toNat + 1 := by
           rcases div_le_succ_or (Nv s0) (Dv s0) (s.regs 0).toNat hDp with h | h
           · exact h
           exfalso
           have hNv := Nv_eq s0
           have hD64 : 18446744073709551616 ≤ Dv s0 := Dv_ge64 ‹_›
           have hP := ‹_ = (s.regs 0).toNat * Dv s0›
           bv_nat
           generalize (s.regs 0).toNat * Dv s0 = P at *
           add_bounds
           omega
         revert hq4 hge h1; clear_all; intros; generalize Nv s0 / Dv s0 = A at *; omega))
  all_goals (
    have hNv := Nv_eq s0
    have hDv := Dv_eq s0
    try rw [nneg _ (BitVec.isLt _)]
    first
      | (apply udiv_post_of s0 ((s.regs 0).toNat * Dv s0) (by simp) (by with_reducible assumption)
         generalize (s.regs 0).toNat * Dv s0 = P at *
         bv_nat; omega)
      | (generalize (s.regs 0).toNat * Dv s0 = P at *
         bv_nat; omega))

-- cut point e + 231
theorem vc_231 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 231) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have hDv := Dv_eq s0
    have hDp : 0 < Dv s0 := Dv_pos ‹_›
    have hD64 : 18446744073709551616 ≤ Dv s0 := Dv_ge64 ‹_›
    have hN128 := Nv_lt s0
    have hinv : Nv s0 = (18446744073709551616 - (s.regs 0).toNat) % 18446744073709551616 * Dv s0 +
        ((s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat) := by with_reducible assumption
    have hR : Dv s0 ≤ (s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat := by
      with_reducible assumption
    have hb := qbound hD64 hN128 hinv hR
    have hq := div_split hDp hinv
    have hc1 := one_le_div hR hDp
    have h0 := (s.regs 0).isLt
    simp only [cuv_eq, RCost]
    try rw [qstep _ (BitVec.isLt _) hb]
    first
      | (revert hq hc1 hb h0; clear_all; intros
         generalize Nv s0 / Dv s0 = A at *
         generalize ((s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat) / Dv s0 = C at *
         omega)
      | (have hv : ((s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat) / Dv s0 ≤ 2 ∧
             2 ≤ ((s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat) / Dv s0 := by
           have h3 := div_le_or ((s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat) (Dv s0) 2 hDp
           have h2 : 2 * Dv s0 ≤ (s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat := by
             have hNv := Nv_eq s0
             bv_nat
             generalize (18446744073709551616 - (s.regs 0).toNat) % 18446744073709551616 * Dv s0 = P at *
             add_bounds
             omega
           refine ⟨?_, (Nat.le_div_iff_mul_le hDp).mpr h2⟩
           rcases h3 with h | h
           · exact h
           exfalso
           have hNv := Nv_eq s0
           bv_nat
           generalize (18446744073709551616 - (s.regs 0).toNat) % 18446744073709551616 * Dv s0 = P at *
           add_bounds
           omega
         revert hq hc1 hb h0 hv; clear_all; intros
         generalize Nv s0 / Dv s0 = A at *
         generalize ((s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat) / Dv s0 = C at *
         omega))
  all_goals (
    have hNv := Nv_eq s0
    have hDv := Dv_eq s0
    have hDp : 0 < Dv s0 := Dv_pos ‹_›
    have hD64 : 18446744073709551616 ≤ Dv s0 := Dv_ge64 ‹_›
    have hN128 := Nv_lt s0
    have hinv : Nv s0 = (18446744073709551616 - (s.regs 0).toNat) % 18446744073709551616 * Dv s0 +
        ((s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat) := by with_reducible assumption
    have hR : Dv s0 ≤ (s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat := by
      with_reducible assumption
    have hle' : (s0.regs 4).toNat * 18446744073709551616 + (s0.regs 3).toNat ≤
        (s.regs 7).toNat * 18446744073709551616 + (s.regs 1).toNat := by
      have h := hR; rw [hDv] at h; exact h
    have hb := qbound hD64 hN128 hinv hR
    have hmul := qsucc_le hinv hR
    have hdiv := (Nat.le_div_iff_mul_le hDp).mpr hmul
    try rw [qstep _ (BitVec.isLt _) hb]
    try rw [qstep _ (BitVec.isLt _) hb] at *
    try simp only [Nat.add_mul, Nat.one_mul] at *
    try (apply udiv_post_q s0 _ (negstep _ hb) (by rw [Nat.add_mul, Nat.one_mul]; exact hmul)
         rw [Nat.add_mul, Nat.one_mul])
    bv_nat
    try (first
      | (have hbr : (s.regs 1).toNat < (s0.regs 3).toNat := by assumption
         simp only [hi_b (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) hbr hle',
           hi_b' (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) hbr hle',
           lo_b (BitVec.isLt _) hbr] at *)
      | (have hbr : (s0.regs 3).toNat ≤ (s.regs 1).toNat := by assumption
         simp only [hi_nb (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) hle',
           lo_nb (BitVec.isLt _) hbr] at *))
    generalize (18446744073709551616 - (s.regs 0).toNat) % 18446744073709551616 * Dv s0 = P at *
    add_bounds
    first | safe omega | grind)

end Builtins.Udivti3
