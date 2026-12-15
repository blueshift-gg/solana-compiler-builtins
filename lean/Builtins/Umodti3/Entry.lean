import Builtins.Umodti3.Annot

/-! # `__umodti3`: the entry and the 33-bit path to its estimate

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

-- entry
theorem vc_entry : EntryVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) := by
  vc_goal [spec, ann]
  div_cut_entry
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq]
    have := dm_le s0
    have := T37_le s0
    by_cases hc : Close s0
    · have := b37_close_le hc; omega
    · have := b37_nclose_le hc
      first
        | omega
        | (rw [dm_lo (by assumption)] at *; omega)
        | (exfalso; exact hc (BitVec.not_lt.mpr (by assumption))))
  all_goals (
    have hN := Nv_eq s0
    have hD := Dv_eq s0
    have h1 := (s0.regs 1).isLt
    have h2 := (s0.regs 2).isLt
    have h3 := (s0.regs 3).isLt
    have h4 := (s0.regs 4).isLt
    first
      | (rw [hN, hD]; bv_nat; first | safe omega | grind)
      | (have hd4 : s0.regs 4 = 0#64 := by with_reducible assumption
         have hd3 : ¬ s0.regs 3 = 0#64 := by with_reducible assumption
         have hdl : s0.regs 3 ≤ 4294967295#64 := by with_reducible assumption
         rw [hd4]
         exact mod_small_core _ _ _
           (Nat.pos_of_ne_zero fun h => hd3 (BitVec.eq_of_toNat_eq (by simpa using h)))
           (by have := BitVec.le_def.mp hdl; simp at this; omega))
      | (apply umod_post s0
         first
           | (have hlt : Nv s0 < Dv s0 := by (rw [hN, hD]; bv_nat; first | safe omega | grind)
              rw [Nat.mod_eq_of_lt hlt, hN] <;> (bv_nat; first | safe omega | grind))
           | (have h0 : Dv s0 = 0 := by (rw [hD]; bv_nat; first | safe omega | grind)
              rw [h0, Nat.mod_zero, hN] <;> (bv_nat; first | safe omega | grind))
           | (have hb1 : 1 * Dv s0 ≤ Nv s0 := by (rw [hN, hD]; bv_nat; first | safe omega | grind)
              have hb2 : Nv s0 < 1 * Dv s0 + Dv s0 := by (rw [hN, hD]; bv_nat; first | safe omega | grind)
              rw [Builtins.Div64.mod_eq_of_bounds hb1 hb2, hN, hD] <;> (bv_nat; first | safe omega | grind))
           | (rw [hN, hD] <;> (bv_nat; simp_all))))

-- cut point e + 37
theorem vc_37 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 37) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq]
    have hcz : cz s0 = min 1 ((s0.regs 4).toNat / 2 ^ 30) := rfl
    rcases b37_b67 s0 with ⟨hh, -, he⟩ | ⟨hh, he⟩ | he <;>
      first
        | omega
        | (rw [h67_shl32 hh]; omega)
        | (exfalso
           have h1 := BitVec.le_def.mp ‹4294967296#64 ≤ s0.regs 4›
           simp only [Hi, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hh h1
           omega))

-- cut point e + 67
theorem vc_67 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 67) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have := b67_b93 s0
    have := h67_eq (s.regs 7)
    simp only [cuv_eq]
    first
      | omega
      | (have := BitVec.le_def.mp ‹4611686018427387904#64 ≤ s.regs 7›
         simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this
         first
           | omega
           | (have := (slt_m1_false _).mp ‹_›; simp only [Nat.reducePow] at this; omega)))

-- cut point e + 93
theorem vc_93 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 93) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have hN := ‹Norm (s0.regs 4) (s.regs 5).toNat›
    obtain ⟨hc64, -, -⟩ := id hN
    have h1 := B93_lo s0
    simp only [cuv_eq]
    first
      | omega
      | (have hc : 33 ≤ (s.regs 5).toNat := by bv_nat; omega
         have hHi := (norm_hi hN).mp hc
         first
           | (have := B93_hi hHi; omega)
           | (have hnc := q64_not_close hN (by omega) (hz := by assumption)
               (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; bv_nat; omega)
              have hq := q64_of_branch hN (by omega) (hz := by assumption)
               (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; bv_nat; omega)
              have := B93_q64 hHi hnc hq
              omega)))
  all_goals (
    have hN := ‹Norm (s0.regs 4) (s.regs 5).toNat›
    obtain ⟨hc64, hc1, hc2⟩ := id hN
    first
      | assumption
      | (bv_nat; omega)
      | exact q33c_le32 hN (by bv_nat; omega) ‹2 ^ 63 ≤ _›
      | exact q33c_shr hN (hk := ‹2 ^ 63 ≤ _›) (hz := by assumption) (by bv_nat; omega)
          (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; bv_nat; omega))

-- cut point e + 105
theorem vc_105 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 105) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals try (apply ‹Q33C _ _›; with_reducible assumption)

-- cut point e + 134
theorem vc_134 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 134) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals try (apply ‹Q33C _ _›; with_reducible assumption)

-- cut point e + 158
theorem vc_158 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 158) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals (
    obtain ⟨hk64, hn1, hn2⟩ := ‹Norm (s0.regs 2) (s.regs 5).toNat›
    have hQ := ‹Q33C (s0.regs 2) (s0.regs 4)› _ hn1
    have hK : ((s.regs 5).toNat <<< 32 % 18446744073709551616) >>> 32 = (s.regs 5).toNat :=
      sh_lo32 (by omega)
    have hdh : (s0.regs 4).toNat * 2 ^ (s.regs 5).toNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (BitVec.le_def.mp ‹s0.regs 4 ≤ s0.regs 2›)) hn2
    have hge := Dv_div_ge s0 (k := (s.regs 5).toNat) (by omega)
    simp only [hK] at *
    first
      | omega
      | (have hk0 : (s.regs 5).toNat = 0 := by bv_nat; omega
         simp only [hk0, Nat.pow_zero, Nat.mul_one, Nat.sub_zero, Nv_div, Dv_div] at *
         first | done | omega)
      | (have hkp : 0 < (s.regs 5).toNat := by bv_nat; omega
         rw [nat_top64 (k := (s.regs 5).toNat)
           (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega) (by omega) hkp hk64
           (by first | exact hn2 | exact hdh) (BitVec.isLt _)]
         first
           | rfl
           | (rw [show (s0.regs 4).toNat * 2 ^ 64 + (s0.regs 3).toNat = Dv s0 from rfl]; omega)))

end Builtins.Umodti3
