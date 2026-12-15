import Builtins.Umodti3.Annot

/-! # `__umodti3`: the 64-bit quotient path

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

-- cut point e + 394
theorem vc_394 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 394) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals (
    obtain ⟨hk64, hn1, hn2⟩ := id (by with_reducible assumption : Norm (s0.regs 4) (s.regs 5).toNat)
    have hk32 : 32 < (s.regs 5).toNat := by with_reducible assumption
    have hK : ((s.regs 5).toNat <<< 32 % 18446744073709551616) >>> 32 % 64 = (s.regs 5).toNat :=
      sh_lo32_mod hk64
    have hge := Dv_div_ge s0 (k := (s.regs 5).toNat) (by omega)
    first
      | assumption
      | exact half_split _ _ (BitVec.isLt _)
      | (rw [hK, nat_top64 (k := (s.regs 5).toNat)
           (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega) rfl (by omega) hk64 hn2
           (BitVec.isLt _)]
         first
           | rfl
           | (rw [show (s0.regs 4).toNat * 2 ^ 64 + (s0.regs 3).toNat = Dv s0 from rfl]; omega)))

-- cut point e + 412
theorem vc_412 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 412) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (
    simp only [cuv_eq]
    have hv63 : 9223372036854775808 ≤ (s.regs 0).toNat := by with_reducible assumption
    have hvl := (s.regs 0).isLt
    have hnl := (s0.regs 2).isLt
    have hut : (s0.regs 2).toNat >>> 1 < (s.regs 0).toNat := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hv := split32 (s.regs 0).toNat
    have hvn1 : 2 ^ 31 ≤ (s.regs 0).toNat >>> 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hvn0 : (s.regs 0).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    by_cases h3 : s0.regs 3 = 0#64
    · rw [la_dlo h3]
      have hS : (s.regs 0).toNat =
          Dv s0 / 2 ^ (64 - (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat) := by
        with_reducible assumption
      have hS32 : 32 < (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat := by
        with_reducible assumption
      obtain ⟨hS64, -, -⟩ := (by with_reducible assumption :
        Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat)
      have hD0 : Dv s0 = (s0.regs 4).toNat * 2 ^ 64 + 0 := by simp [Dv, h3]
      have hlo := v1_lo_zero hD0 hS32 hS64
      rw [← hS] at hlo
      have hv0 : (s.regs 0).toNat = (s.regs 0).toNat >>> 32 * 2 ^ 32 + 0 := by
        rw [← hlo]; exact split32 _
      have hun : (s.regs 3).toNat >>> 32 < 2 ^ 32 := by
        have := (s.regs 3).isLt; rw [Nat.shiftRight_eq_div_pow]; omega
      have hle := kle0 (ut := (s0.regs 2).toNat >>> 1) hv0 hun
      simp only [Nat.reducePow] at hle
      exact lcost_entry_0 hle (by decide)
    · by_cases hM : (s0.regs 2).toNat ≤ 2 ^ 63
      · rw [la_mag h3 hM]
        have hle := kle1 (un := (s.regs 3).toNat >>> 32) hv hvn1 hvn0
          (show (s0.regs 2).toNat >>> 1 ≤ 2 ^ 62 by rw [Nat.shiftRight_eq_div_pow]; omega)
        simp only [Nat.reducePow] at hle
        exact lcost_entry_m hle (by decide)
      · rw [la_nmag h3 hM]
        have hle := kle (un := (s.regs 3).toNat >>> 32) hv hvn1 hvn0 hut
        simp only [Nat.reducePow] at hle
        exact lcost_entry_t hle (by decide))
  all_goals (
    have hv63 : 9223372036854775808 ≤ (s.regs 0).toNat := by with_reducible assumption
    have hvl := (s.regs 0).isLt
    have hnl := (s0.regs 2).isLt
    have hut : (s0.regs 2).toNat >>> 1 < (s.regs 0).toNat := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hutl : (s0.regs 2).toNat >>> 1 < 18446744073709551616 := by omega
    have hv := split32 (s.regs 0).toNat
    have hvn1 : 2 ^ 31 ≤ (s.regs 0).toNat >>> 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hvn1' : (s.regs 0).toNat >>> 32 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hvn0 : (s.regs 0).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hun : (s.regs 3).toNat >>> 32 < 2 ^ 32 := by
      have := (s.regs 3).isLt; rw [Nat.shiftRight_eq_div_pow]; omega
    have hge := kge (un := (s.regs 3).toNat >>> 32) (ut := (s0.regs 2).toNat >>> 1) hv (by omega) hun
    have hle := kle (un := (s.regs 3).toNat >>> 32) hv hvn1 hvn0 hut
    simp only [Nat.reducePow] at hge hle
    first
      | safe (obtain ⟨_, _, _⟩ := id (by with_reducible assumption : Norm _ _); with_reducible assumption)
      | safe omega
      | exact rhat_add hutl
      | (rw [sub_div_mul hutl]
         have := Nat.mod_lt ((s0.regs 2).toNat >>> 1) (show 0 < (s.regs 0).toNat >>> 32 by omega)
         safe omega)
      | (rw [Nat.add_assoc, split32' _ (s.regs 3).isLt, Nat.shiftRight_eq_div_pow]
         exact (by with_reducible assumption : _ = Nv s0 / 2)))

-- cut point e + 438
theorem vc_438 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 438) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (
    simp only [cuv_eq]
    first
      | exact lcost_exit (by decide)
      | (have hinv : (s.regs 5).toNat + (s.regs 7).toNat * (s.regs 8).toNat = (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat := by
           with_reducible assumption
         have hv : (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat = (s.regs 8).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat := by with_reducible assumption
         have hut : (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by with_reducible assumption
         have hun : (s.regs 2).toNat < 2 ^ 32 := by with_reducible assumption
         have hrh : (s.regs 5).toNat < 2 ^ 32 := by with_reducible assumption
         have hvn1 : 2 ^ 31 ≤ (s.regs 8).toNat := by with_reducible assumption
         have hvn1' : (s.regs 8).toNat < 2 ^ 32 := by with_reducible assumption
         have hvn0 : (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
         have hqle : (s.regs 7).toNat ≤ ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat + 2 := by
           with_reducible assumption
         have hq64 := (s.regs 7).isLt
         have hgt : ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat < (s.regs 7).toNat := by
           first
             | (have hA : 4294967295#64 < s.regs 7 := by with_reducible assumption
                have hq32 : 2 ^ 32 ≤ (s.regs 7).toNat := by
                  have := BitVec.lt_def.mp hA; simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this; omega
                exact kbig_gt hv hut hun hq32)
             | (have hB1 : s.regs 7 ≤ 4294967295#64 := by with_reducible_and_instances assumption
                have hB2 : s.regs 5 <<< 32 ||| s.regs 2 < s.regs 7 * (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8) := by
                  with_reducible_and_instances assumption
                exact ktest_gt hv hinv (ktest_true_bv hB1 hvn0 hrh hun hB2))
         simp only [Nat.reducePow] at hgt hqle
         first
           | exact lcost_break hgt (by decide)
           | (have hq1 := qdec (q := (s.regs 7).toNat) (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt) hq64
              have hr1 := add_nowrap (a := (s.regs 5).toNat) (b := (s.regs 8).toNat) (by omega)
              have hnb : (s.regs 5).toNat + (s.regs 8).toNat ≤ 4294967295 := by
                have h := BitVec.le_def.mp ‹s.regs 5 + s.regs 8 ≤ 4294967295#64›
                rw [Sbpf.toNat_add', BitVec.toNat_ofNat] at h; simp only [Nat.reducePow, Nat.reduceMod] at h
                rw [hr1] at h; exact h
              try simp only [Nat.reducePow] at hq1 hr1
              rw [hq1, hr1]
              exact lcost_step hgt hqle rfl rfl hvn1 hnb (by decide))))
  all_goals (
    have hinv : (s.regs 5).toNat + (s.regs 7).toNat * (s.regs 8).toNat = ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8)).toNat := by
      with_reducible assumption
    have hv : (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat =
        (s.regs 8).toNat * 2 ^ 32 + ((readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8)).toNat := by with_reducible assumption
    have hut : ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8)).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by
      with_reducible assumption
    have hun : (s.regs 2).toNat < 2 ^ 32 := by with_reducible assumption
    have hrh : (s.regs 5).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn1 : 2 ^ 31 ≤ (s.regs 8).toNat := by with_reducible assumption
    have hvn1' : (s.regs 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn0 : ((readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8)).toNat < 2 ^ 32 := by with_reducible assumption
    have hqge : (((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8)).toNat * 2 ^ 32 + (s.regs 2).toNat) /
        (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat ≤ (s.regs 7).toNat := by
      with_reducible assumption
    have hqle : (s.regs 7).toNat ≤ (((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8)).toNat * 2 ^ 32 + (s.regs 2).toNat) /
        (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat + 2 := by
      with_reducible assumption
    have hdig := kdig (un := (s.regs 2).toNat) hv hut hun
    have hq64 := (s.regs 7).isLt
    obtain ⟨hN1, hN2, hN3⟩ := id (by with_reducible assumption : Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat)
    first
      | with_reducible assumption
      | (have hA : 4294967295#64 < s.regs 7 := by with_reducible assumption
         have hq32 : 2 ^ 32 ≤ (s.regs 7).toNat := by
           have := BitVec.lt_def.mp hA; simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this; omega
         have hgt := kbig_gt hv hut hun hq32
         have hq0 : 0 < (s.regs 7).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 7).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 5).toNat) (b := (s.regs 8).toNat) (by omega)
         have hs := sub1_mul (s.regs 7).toNat (s.regs 8).toNat hq0
         bv_nat
         try simp only [hq1, hr1, Nat.reducePow] at *
         first
           | safe omega
           | (have hbr := kbreak_le (un := (s.regs 2).toNat) (q := (s.regs 7).toNat - 1) (ut := ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8)).toNat)
                (rhat := (s.regs 5).toNat + (s.regs 8).toNat) hv (by omega)
                (by omega) (by omega) (by omega) hvn0
              try simp only [Nat.reducePow] at hbr
              safe omega))
      | (have hB1 : s.regs 7 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hB2 : s.regs 5 <<< 32 ||| s.regs 2 < s.regs 7 * (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8) := by with_reducible_and_instances assumption
         have ht := ktest_true_bv hB1 hvn0 hrh hun hB2
         have hgt := ktest_gt hv hinv ht
         have hq0 : 0 < (s.regs 7).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 7).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 5).toNat) (b := (s.regs 8).toNat) (by omega)
         have hs := sub1_mul (s.regs 7).toNat (s.regs 8).toNat hq0
         bv_nat
         try simp only [hq1, hr1, Nat.reducePow] at *
         first
           | safe omega
           | (have hbr := kbreak_le (un := (s.regs 2).toNat) (q := (s.regs 7).toNat - 1) (ut := ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8)).toNat)
                (rhat := (s.regs 5).toNat + (s.regs 8).toNat) hv (by omega)
                (by omega) (by omega) (by omega) hvn0
              try simp only [Nat.reducePow] at hbr
              safe omega))
      | (have hB1 : s.regs 7 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hC : s.regs 7 * (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8) ≤ s.regs 5 <<< 32 ||| s.regs 2 := by with_reducible_and_instances assumption
         have ht := ktest_false_bv hB1 hvn0 hrh hun hC
         have hle := ktest_le hv (by omega : 0 < (s.regs 8).toNat) hinv ht
         bv_nat
         try simp only [Nat.reducePow] at *
         safe omega))

-- cut point e + 446
theorem vc_446 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 446) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (
    simp only [cuv_eq]
    have hq1 : (s.regs 7).toNat = ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by
      with_reducible assumption
    have hv : (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat = (s.regs 8).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat := by with_reducible assumption
    have hut : (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by with_reducible assumption
    have hun : (s.regs 2).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn1 : 2 ^ 31 ≤ (s.regs 8).toNat := by with_reducible assumption
    have hvn0 : (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hvl := (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).isLt
    have hvpos : 0 < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by omega
    have hX := un21_eq' hq1 hvpos hut hun hvl
    try simp only [hX, Nat.mod_add_div']
    have hXv : ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) % (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := Nat.mod_lt _ hvpos
    have hle := kle (un := (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) hv hvn1 hvn0 hXv
    have hR0 := rhat0_eq' (vn1 := (s.regs 8).toNat) hq1 hvpos hut hun hvl
    refine lcost_entry ?_ (by decide)
    try simp only [hR0, hX, Nat.mod_add_div']
    first
      | exact hle
      | (simp only [Nat.reducePow] at *; omega))
  all_goals (
    obtain ⟨hN1, hN2, hN3⟩ := id (by with_reducible assumption : Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat)
    have hq1 : (s.regs 7).toNat = ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by
      with_reducible assumption
    have hv : (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat = (s.regs 8).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat := by with_reducible assumption
    have hut : (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by with_reducible assumption
    have hun : (s.regs 2).toNat < 2 ^ 32 := by with_reducible assumption
    have hun0 : (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn1 : 2 ^ 31 ≤ (s.regs 8).toNat := by with_reducible assumption
    have hvn1' : (s.regs 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn0 : (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hvl := (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).isLt
    have hvpos : 0 < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by omega
    have hX := un21_eq' hq1 hvpos hut hun hvl
    have hR0 := rhat0_eq' (vn1 := (s.regs 8).toNat) hq1 hvpos hut hun hvl
    try simp only [hR0, hX, Nat.mod_add_div']
    have hXv : ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) % (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := Nat.mod_lt _ hvpos
    have hge := kge (ut := ((readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 2 ^ 32 + (s.regs 2).toNat) % (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat) hv (by omega) hun0
    have hle := kle (un := (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) hv hvn1 hvn0 hXv
    have hdig := kdig hv hut hun
    first
      | with_reducible assumption
      | exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
      | (try simp only [Nat.reducePow] at *
         safe omega)
      | (have hg : (readLE s.mem (s0.regs 10 + 18446744073709551568#64) 8).toNat * 18446744073709551616 + (s.regs 2).toNat * 4294967296 + (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat =
            Nv s0 / 2 := by
           first | with_reducible assumption | (simp only [Nat.reducePow] at *; with_reducible assumption)
         exact glob_step2 hvpos hq1 hg))

-- cut point e + 460
theorem vc_460 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 460) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (
    simp only [cuv_eq]
    first
      | exact lcost_exit (by decide)
      | (have hv : (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat = (s.regs 8).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat := by with_reducible assumption
         have hut : ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by
           with_reducible assumption
         have hun : (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
         have hrh : (s.regs 2).toNat < 2 ^ 32 := by with_reducible assumption
         have hvn1 : 2 ^ 31 ≤ (s.regs 8).toNat := by with_reducible assumption
         have hvn1' : (s.regs 8).toNat < 2 ^ 32 := by with_reducible assumption
         have hvn0 : (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
         have hqle : (s.regs 0).toNat ≤ (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 +
             (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat + 2 := by with_reducible assumption
         have hq64 := (s.regs 0).isLt
         have hinv : (s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat =
             ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) := rfl
         have hgt : (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) /
             (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat < (s.regs 0).toNat := by
           first
             | (have hA : 4294967295#64 < s.regs 0 := by with_reducible_and_instances assumption
                have hq32 : 2 ^ 32 ≤ (s.regs 0).toNat := by
                  have := BitVec.lt_def.mp hA; simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this; omega
                exact kbig_gt hv hut hun hq32)
             | (have hB1 : s.regs 0 ≤ 4294967295#64 := by with_reducible_and_instances assumption
                have hB2 : s.regs 2 <<< 32 ||| (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8) < s.regs 0 * (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8) := by
                  with_reducible_and_instances assumption
                exact ktest_gt hv hinv
                  (ktest_true_bv hB1 hvn0 hrh hun hB2))
         simp only [Nat.reducePow] at hgt hqle
         first
           | exact lcost_break hgt (by decide)
           | (have hq0 : 0 < (s.regs 0).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
              have hq1 := qdec (q := (s.regs 0).toNat) hq0 hq64
              have hr1 := add_nowrap (a := (s.regs 2).toNat) (b := (s.regs 8).toNat) (by omega)
              have hs := sub1_mul (s.regs 0).toNat (s.regs 8).toNat hq0
              have hut' : (s.regs 2).toNat + (s.regs 8).toNat + ((s.regs 0).toNat - 1) * (s.regs 8).toNat =
                  (s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat := by omega
              have hnb : (s.regs 2).toNat + (s.regs 8).toNat ≤ 4294967295 := by
                have h := BitVec.lt_def.mp ‹s.regs 2 + s.regs 8 < 4294967296#64›
                rw [Sbpf.toNat_add', BitVec.toNat_ofNat] at h; simp only [Nat.reducePow, Nat.reduceMod] at h
                rw [hr1] at h; omega
              try simp only [Nat.reducePow] at hq1 hr1
              rw [hq1, hr1, hut']
              exact lcost_step hgt hqle rfl rfl hvn1 hnb (by decide))))
  all_goals (
    obtain ⟨hN1, hN2, hN3⟩ := id (by with_reducible assumption : Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat)
    have hv : (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat = (s.regs 8).toNat * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat := by with_reducible assumption
    have hut : ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) < (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by with_reducible assumption
    have hun : (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hrh : (s.regs 2).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn1 : 2 ^ 31 ≤ (s.regs 8).toNat := by with_reducible assumption
    have hvn1' : (s.regs 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn0 : (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 2 ^ 32 := by with_reducible assumption
    have hq1lt : (s.regs 7).toNat < 2 ^ 32 := by with_reducible assumption
    have hr3a : 4294967295 ≤ (4294967295#64).toNat := by simp
    have hr3b : (4294967295#64).toNat ≤ 4294967296 := by simp
    have hqge : (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat ≤ (s.regs 0).toNat := by
      with_reducible assumption
    have hqle : (s.regs 0).toNat ≤ (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat + 2 := by
      with_reducible assumption
    have hglob : (s.regs 7).toNat * 2 ^ 32 + (((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) * 2 ^ 32 + (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat =
        Nv s0 / 2 / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by with_reducible assumption
    have hdig := kdig (ut := ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat)) (un := (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) hv hut hun
    have hq64 := (s.regs 0).isLt
    have hinv : (s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat = ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) := rfl
    simp only [Nat.reducePow] at hglob hqge hqle hdig
    first
      | with_reducible assumption
      | (have hA : 4294967295#64 < s.regs 0 := by with_reducible_and_instances assumption
         have hq32 : 2 ^ 32 ≤ (s.regs 0).toNat := by have := BitVec.lt_def.mp hA; omega
         have hgt := kbig_gt hv hut hun hq32
         have hq0 : 0 < (s.regs 0).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 0).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 2).toNat) (b := (s.regs 8).toNat) (by omega)
         have hs := sub1_mul (s.regs 0).toNat (s.regs 8).toNat hq0
         have hut' : (s.regs 2).toNat + (s.regs 8).toNat + ((s.regs 0).toNat - 1) * (s.regs 8).toNat = ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) := by omega
         first
           | (bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              safe omega)
           | (have hbr := kbreak_le (un := (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) (q := (s.regs 0).toNat - 1) (ut := ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat))
                (rhat := (s.regs 2).toNat + (s.regs 8).toNat) hv (by omega)
                (by omega) (by bv_nat; omega) (by omega) hvn0
              bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              safe omega))
      | (have hB1 : s.regs 0 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hB2 : s.regs 2 <<< 32 ||| readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 < s.regs 0 * (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8) := by with_reducible_and_instances assumption
         have ht := ktest_true_bv' (by have := BitVec.le_def.mp hB1; omega) hvn0 hrh hun hB2
         have hgt := ktest_gt hv hinv ht
         have hq0 : 0 < (s.regs 0).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 0).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 2).toNat) (b := (s.regs 8).toNat) (by omega)
         have hs := sub1_mul (s.regs 0).toNat (s.regs 8).toNat hq0
         have hut' : (s.regs 2).toNat + (s.regs 8).toNat + ((s.regs 0).toNat - 1) * (s.regs 8).toNat = ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat) := by omega
         first
           | (bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              safe omega)
           | (have hbr := kbreak_le (un := (readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8).toNat) (q := (s.regs 0).toNat - 1) (ut := ((s.regs 2).toNat + (s.regs 0).toNat * (s.regs 8).toNat))
                (rhat := (s.regs 2).toNat + (s.regs 8).toNat) hv (by omega)
                (by omega) (by bv_nat; omega) (by omega) hvn0
              bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              safe omega))
      | (have hB1 : s.regs 0 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hC : s.regs 0 * (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8) ≤ s.regs 2 <<< 32 ||| readLE s.mem (s0.regs 10 + 18446744073709551592#64) 8 := by with_reducible_and_instances assumption
         have ht := ktest_false_bv' (by have := BitVec.le_def.mp hB1; omega) hvn0 hrh hun hC
         have hle := ktest_le hv (by omega : 0 < (s.regs 8).toNat) hinv ht
         simp only [Nat.reducePow] at hle
         safe omega))

-- cut point e + 476
theorem vc_476 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 476) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals (
    obtain ⟨hN1, hN2, hN3⟩ := id (by with_reducible assumption : Norm (s0.regs 4) (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat)
    have hV1 : (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat = Dv s0 / 2 ^ (64 - (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat) := by with_reducible assumption
    have hge := Dv_div_ge s0 (k := (readLE s.mem (s0.regs 10 + 18446744073709551584#64) 8).toNat) (by omega)
    have hV63 : 2 ^ 63 ≤ (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by rw [hV1]; omega
    have hQ : (s.regs 7).toNat * 4294967296 + (s.regs 0).toNat = Nv s0 / 2 / (readLE s.mem (s0.regs 10 + 18446744073709551576#64) 8).toNat := by
      with_reducible assumption
    have h0 : (s.regs 0).toNat < 4294967296 := by with_reducible assumption
    have h1 : (s.regs 7).toNat < 4294967296 := by with_reducible assumption
    obtain ⟨hE1, hE2, hE3⟩ := qu64_E (Nv_lt s0) hN1 hV1 hV63 h0 h1 hQ (sh_xor63 hN1)
    first
      | (have hz := E_of_bv (by with_reducible_and_instances assumption)
         rw [hz] at hE2
         try rw [hz]
         simp only [Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at hE2
         try simp only [Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
         omega)
      | (have hz := E_of_bv_ne (by with_reducible_and_instances assumption)
         rw [qdec' (Nat.pos_of_ne_zero hz) hE3]
         first | exact hE1 | exact est2_of_E hE1 hE2 (Nat.pos_of_ne_zero hz)))

-- cut point e + 488
theorem vc_488 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 488) := by
  vc_goal [spec, ann]
  div_cut [R128]
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals (
    have hle : (s.regs 0).toNat * Dv s0 ≤ Nv s0 := by with_reducible assumption
    have hlt : Nv s0 < (s.regs 0).toNat * Dv s0 + 2 * Dv s0 := by with_reducible assumption
    have hP := mul64_dv s0 _ (BitVec.isLt _) hle
    first
      | (rw [hP]; exact hle)
      | (rw [hP]; exact Nat.mul_mod_left _ _)
      | (rw [hP]; exact hlt))

-- cut point e + 528
theorem vc_528 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 528) := by
  vc_goal [spec, ann]
  div_cut
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq]
    have := dm_le s0
    have := dx_eq s0
    first
      | omega
      | (have hPle : R128 (s.regs 7) (s.regs 8) ≤ Nv s0 := by with_reducible assumption
         have hPlt : Nv s0 < R128 (s.regs 7) (s.regs 8) + 2 * Dv s0 := by with_reducible assumption
         have hPD : R128 (s.regs 7) (s.regs 8) % Dv s0 = 0 := by with_reducible assumption
         first
           | (have hB := borrow_one (BitVec.lt_def.mp (by with_reducible assumption : s0.regs 1 < s.regs 8))
              have hR := R128_sub (nh := s0.regs 2) (nl := s0.regs 1) (ph := s.regs 7) hB hPle
              rw [R128_nv] at hR
              have := ex_of_costly s0 hR (by with_reducible assumption) (by with_reducible assumption)
                hPle hPlt hPD ‹_›
              omega)
           | (have h1 := BitVec.le_def.mp ‹s.regs 8 ≤ s0.regs 1›
              have hB := borrow_zero h1
              have hR := R128_sub0 (nh := s0.regs 2) (nl := s0.regs 1) (ph := s.regs 7) hB hPle
              rw [R128_nv] at hR
              have := ex_of_costly s0 hR (by with_reducible assumption) (by with_reducible assumption)
                hPle hPlt hPD ‹_›
              have h2 := BitVec.le_def.mp ‹s0.regs 3 ≤ s0.regs 1 - s.regs 8›
              rw [Sbpf.toNat_sub'] at h2
              have := (s0.regs 1).isLt
              have := (s.regs 8).isLt
              rw [dm_nlo (not_lo_of_nb (p := (s.regs 8).toNat) h1 (by omega))] at *
              omega)))
  all_goals (
    have hPle : R128 (s.regs 7) (s.regs 8) ≤ Nv s0 := by with_reducible assumption
    have hPlt : Nv s0 < R128 (s.regs 7) (s.regs 8) + 2 * Dv s0 := by with_reducible assumption
    have hPD : R128 (s.regs 7) (s.regs 8) % Dv s0 = 0 := by with_reducible assumption
    first
      | have hB := borrow_one (BitVec.lt_def.mp (by with_reducible assumption : s0.regs 1 < s.regs 8))
      | have hB := borrow_zero (BitVec.le_def.mp (by with_reducible assumption : s.regs 8 ≤ s0.regs 1))
    first
      | have hR := R128_sub0 (nh := s0.regs 2) (nl := s0.regs 1) (ph := s.regs 7) hB hPle
      | have hR := R128_sub (nh := s0.regs 2) (nl := s0.regs 1) (ph := s.regs 7) hB hPle
    rw [R128_nv] at hR
    first
      | ((with_reducible refine umod_post_rem s0 hB hPD hPle ?_)
         suffices hs : Nv s0 - R128 (s.regs 7) (s.regs 8) < Dv s0 by omega
         rw [← hR, ← R128_dv]
         first
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (by with_reducible assumption)))
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (fun h => (by with_reducible assumption : ¬ _ = _) h.symm)))
           | exact R128_lt_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
           | exact R128_lt_of (Or.inr ⟨by with_reducible assumption, BitVec.lt_def.mp (by with_reducible assumption)⟩)
           | exact R128_lt_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.lt_def.mp (by with_reducible assumption)⟩)
           | exact R128_lt_of2 (BitVec.le_def.mp (by with_reducible assumption)) (BitVec.lt_def.mp (by with_reducible assumption))
         )
      | ((with_reducible refine umod_post_rem0 s0 hB hPD hPle ?_)
         suffices hs : Nv s0 - R128 (s.regs 7) (s.regs 8) < Dv s0 by omega
         rw [← hR, ← R128_dv]
         first
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (by with_reducible assumption)))
           | exact R128_lt_of (Or.inl (bv_lt_of_le_ne (by with_reducible assumption) (fun h => (by with_reducible assumption : ¬ _ = _) h.symm)))
           | exact R128_lt_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
           | exact R128_lt_of (Or.inr ⟨by with_reducible assumption, BitVec.lt_def.mp (by with_reducible assumption)⟩)
           | exact R128_lt_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.lt_def.mp (by with_reducible assumption)⟩)
           | exact R128_lt_of2 (BitVec.le_def.mp (by with_reducible assumption)) (BitVec.lt_def.mp (by with_reducible assumption))
         )
      | ((with_reducible refine umod_post_rem2 s0 hB ?_ hPD ?_ hPlt)
         · first
             | exact borrow_one (BitVec.lt_def.mp (by with_reducible assumption))
             | exact borrow_zero (BitVec.le_def.mp (by with_reducible assumption))
         · suffices hs : Dv s0 ≤ Nv s0 - R128 (s.regs 7) (s.regs 8) by omega
           rw [← hR, ← R128_dv]
           first
             | exact R128_ge_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
             | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
             | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩)
         )
      | ((with_reducible refine umod_post_rem2_0 s0 hB ?_ hPD ?_ hPlt)
         · first
             | exact borrow_one (BitVec.lt_def.mp (by with_reducible assumption))
             | exact borrow_zero (BitVec.le_def.mp (by with_reducible assumption))
         · suffices hs : Dv s0 ≤ Nv s0 - R128 (s.regs 7) (s.regs 8) by omega
           rw [← hR, ← R128_dv]
           first
             | exact R128_ge_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
             | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
             | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩)
         )
      | ((with_reducible refine umod_post_rem2_00 s0 hB ?_ hPD ?_ hPlt)
         · first
             | exact borrow_one (BitVec.lt_def.mp (by with_reducible assumption))
             | exact borrow_zero (BitVec.le_def.mp (by with_reducible assumption))
         · suffices hs : Dv s0 ≤ Nv s0 - R128 (s.regs 7) (s.regs 8) by omega
           rw [← hR, ← R128_dv]
           first
             | exact R128_ge_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
             | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
             | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩)
         )
      | ((with_reducible refine umod_post_rem2_10 s0 hB ?_ hPD ?_ hPlt)
         · first
             | exact borrow_one (BitVec.lt_def.mp (by with_reducible assumption))
             | exact borrow_zero (BitVec.le_def.mp (by with_reducible assumption))
         · suffices hs : Dv s0 ≤ Nv s0 - R128 (s.regs 7) (s.regs 8) by omega
           rw [← hR, ← R128_dv]
           first
             | exact R128_ge_of (Or.inl (BitVec.lt_def.mp (by with_reducible assumption)))
             | exact R128_ge_of (Or.inr ⟨by with_reducible assumption, BitVec.le_def.mp (by with_reducible assumption)⟩)
             | exact R128_ge_of (Or.inr ⟨(by with_reducible assumption : _ = _).symm, BitVec.le_def.mp (by with_reducible assumption)⟩)
         ))

-- cut point e + 550
theorem vc_550 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 550) := by
  vc_goal [spec, ann]
  div_cut

end Builtins.Umodti3
