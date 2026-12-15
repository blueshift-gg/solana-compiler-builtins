import Builtins.Udivti3.Annot

/-! # `__udivti3`: the entry and the 33-bit path to its estimate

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

-- entry
theorem vc_entry : EntryVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) := by
  vc_goal [spec, ann]
  div_cut_entry
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq]
    have := dl_le s0
    have := ml_le s0
    by_cases hc : Close s0
    · rw [B35_close hc]; omega
    · rw [B35_nclose hc]
      first
        | omega
        | (rw [dl_lo (by assumption)]; omega)
        | (exfalso; exact hc (BitVec.not_lt.mpr (by assumption))))
  all_goals (
    have hNv := Nv_eq s0
    have hDv := Dv_eq s0
    have h1 := (s0.regs 1).isLt
    have h2 := (s0.regs 2).isLt
    have h3 := (s0.regs 3).isLt
    have h4 := (s0.regs 4).isLt
    first
      | (apply udiv_post0 s0
         first
           | (have hD : Dv s0 = 0 := by bv_nat; omega
              rw [hD, Nat.div_zero])
           | (apply Nat.div_eq_of_lt
              bv_nat
              first | safe omega | grind))
      | (apply udiv_post1 s0
         all_goals bv_nat
         all_goals first | safe omega | grind)
      | (apply udiv_post s0
         have hn : s0.regs 2 = 0#64 := by assumption
         have hd : s0.regs 4 = 0#64 := by assumption
         simp [Nv, Dv, hn, hd])
      | (have hd4 : s0.regs 4 = 0#64 := by assumption
         have hd3 : ¬ s0.regs 3 = 0#64 := by assumption
         have hdl : s0.regs 3 ≤ 4294967295#64 := by assumption
         rw [hd4]
         exact div_small_core _ _ _
           (Nat.pos_of_ne_zero fun h => hd3 (BitVec.eq_of_toNat_eq (by simpa using h)))
           (by have := BitVec.le_def.mp hdl; simp at this; omega))
      | (bv_nat; first | safe omega | grind))

-- cut point e + 35
theorem vc_35 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 35) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq]
    rcases b35_b65 s0 ‹¬ s0.regs 4 = 0#64› with ⟨hh, -, he⟩ | ⟨hh, he⟩ | he <;>
      ((try simp only [Hi] at *); bv_nat; omega))

-- cut point e + 65
theorem vc_65 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 65) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have := b65_b89 s0
    simp only [cuv_eq]
    first
      | omega
      | (have := (slt_m1_false _).mp ‹_›; simp only [Nat.reducePow] at this; omega))

-- cut point e + 89
theorem vc_89 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 89) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    have hN := ‹Norm (s0.regs 4) (s.regs 8).toNat›
    obtain ⟨hc64, -, -⟩ := id hN
    have h1 := B89_lo s0
    simp only [cuv_eq]
    first
      | omega
      | (have hc : 33 ≤ (s.regs 8).toNat := by bv_nat; omega
         have hHi := (norm_hi hN).mp hc
         first
           | (have := B89_hi hHi; omega)
           | (rw [B89_q64 hHi (q64_not_close hN (by omega) (hz := by assumption)
               (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; bv_nat; omega))]; omega)))
  all_goals (
    have hN := ‹Norm (s0.regs 4) (s.regs 8).toNat›
    obtain ⟨hc64, hc1, hc2⟩ := id hN
    first
      | assumption
      | (bv_nat; omega)
      | exact q33c_le32 hN (by bv_nat; omega) ‹2 ^ 63 ≤ _›
      | exact q33c_shr hN (hk := ‹2 ^ 63 ≤ _›) (hz := by assumption) (by bv_nat; omega)
          (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; bv_nat; omega))

-- cut point e + 101
theorem vc_101 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 101) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals try (apply ‹Q33C _ _›; with_reducible assumption)

-- cut point e + 130
theorem vc_130 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 130) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals try (apply ‹Q33C _ _›; with_reducible assumption)

-- cut point e + 154
theorem vc_154 : CutVC Builtins.Generated.Code.udivti3.prog e₀ spec (ann e₀) (e₀ + 154) := by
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

end Builtins.Udivti3
