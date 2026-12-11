import Builtins.Umodti3.Annot

/-! # `__umodti3`: the 64-bit divisor path (d_hi = 0, d_lo ≥ 2^32)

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

-- cut point e + 270
theorem vc_270 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 270) := by
  vc_goal [spec, ann]
  div_cut

-- cut point e + 289
theorem vc_289 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 289) := by
  vc_goal [spec, ann]
  div_cut

-- cut point e + 314
theorem vc_314 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 314) := by
  vc_goal [spec, ann]
  div_cut
  all_goals (
    obtain ⟨hk64, hn1, hn2⟩ := id (by with_reducible assumption : Norm (s0.regs 3) (s.regs 2).toNat)
    have hK : ((s.regs 2).toNat <<< 32 % 18446744073709551616) >>> 32 % 64 = (s.regs 2).toNat :=
      sh_lo32_mod hk64
    have hK' : ((s.regs 2).toNat <<< 32 % 18446744073709551616) >>> 32 = (s.regs 2).toNat :=
      sh_lo32 (by omega)
    have hr9 : (s.regs 9).toNat = (s0.regs 2).toNat % (s0.regs 3).toNat := by with_reducible assumption
    have hd32 : 4294967296 ≤ (s0.regs 3).toNat := by with_reducible assumption
    have h4 : s0.regs 4 = 0#64 := by with_reducible assumption
    have hd0 : 0 < (s0.regs 3).toNat := by omega
    have hrd : (s.regs 9).toNat < (s0.regs 3).toNat := by rw [hr9]; exact Nat.mod_lt _ hd0
    have hrk : (s.regs 9).toNat * 2 ^ (s.regs 2).toNat < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hrd (Nat.two_pow_pos _)) (Nat.le_of_lt hn2)
    have hv : (s0.regs 3).toNat <<< (s.regs 2).toNat % 18446744073709551616 =
        (s0.regs 3).toNat * 2 ^ (s.regs 2).toNat := by rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hn2]
    have hlo : (s0.regs 1).toNat <<< (s.regs 2).toNat % 18446744073709551616 =
        (s0.regs 1).toNat * 2 ^ (s.regs 2).toNat % 18446744073709551616 := by rw [Nat.shiftLeft_eq]
    simp only [hK, hK', Nat.mod_eq_of_lt hk64] at ⊢
    try rw [hv]
    try rw [hlo]
    all_goals (
    first
        | safe omega
        | (have hk0 : (s.regs 2).toNat = 0 := by safe (bv_nat; omega)
           simp only [hk0, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (BitVec.isLt _)] at *
           first | omega | (rw [hr9]; exact du_mod_split s0 h4))
        | (have hk0 : 0 < (s.regs 2).toNat := by safe (bv_nat; omega)
           rw [nat_top64 (k := (s.regs 2).toNat) (by simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega)
             rfl hk0 hk64 hrk (BitVec.isLt _)]
           first
             | exact top_lt hrd (BitVec.isLt _) (by omega)
             | exact du_mod_shift s0 h4 hr9 hk64)))

-- cut point e + 329
theorem vc_329 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 329) := by
  vc_goal [spec, ann]
  div_cut
  all_goals (
    have hut : (s.regs 9).toNat < (s.regs 3).toNat := by with_reducible assumption
    have hv63 : 9223372036854775808 ≤ (s.regs 3).toNat := by with_reducible assumption
    have hvl := (s.regs 3).isLt
    have hutl := (s.regs 9).isLt
    have hv := split32 (s.regs 3).toNat
    have hvn1 : 2 ^ 31 ≤ (s.regs 3).toNat >>> 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hvn1' : (s.regs 3).toNat >>> 32 < 2 ^ 32 := by rw [Nat.shiftRight_eq_div_pow]; omega
    have hvn0 : (s.regs 3).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hun : (s.regs 1).toNat >>> 32 < 2 ^ 32 := by
      have := (s.regs 1).isLt; rw [Nat.shiftRight_eq_div_pow]; omega
    have hge := kge (un := (s.regs 1).toNat >>> 32) (ut := (s.regs 9).toNat) hv (by omega) hun
    have hle := kle (un := (s.regs 1).toNat >>> 32) hv hvn1 hvn0 hut
    simp only [Nat.reducePow] at hge hle
    first
      | safe omega
      | exact rhat_add hutl
      | (rw [sub_div_mul hutl]
         have := Nat.mod_lt (s.regs 9).toNat (show 0 < (s.regs 3).toNat >>> 32 by omega)
         safe omega)
      | (rw [Nat.add_assoc, split32' _ (s.regs 1).isLt]; with_reducible assumption))

-- cut point e + 352
theorem vc_352 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 352) := by
  vc_goal [spec, ann]
  div_cut
  all_goals (
    have hinv : (s.regs 2).toNat + (s.regs 6).toNat * (s.regs 5).toNat = (s.regs 9).toNat := by
      with_reducible assumption
    have hv : (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat =
        (s.regs 5).toNat * 2 ^ 32 + (s.regs 0).toNat := by with_reducible assumption
    have hut : (s.regs 9).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := by
      with_reducible assumption
    have hun : (s.regs 3).toNat < 2 ^ 32 := by with_reducible assumption
    have hrh : (s.regs 2).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn1 : 2 ^ 31 ≤ (s.regs 5).toNat := by with_reducible assumption
    have hvn1' : (s.regs 5).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn0 : (s.regs 0).toNat < 2 ^ 32 := by with_reducible assumption
    have hqge : ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) /
        (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat ≤ (s.regs 6).toNat := by
      with_reducible assumption
    have hqle : (s.regs 6).toNat ≤ ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) /
        (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat + 2 := by
      with_reducible assumption
    have hdig := kdig (un := (s.regs 3).toNat) hv hut hun
    have hq64 := (s.regs 6).isLt
    first
      | (have hA : 4294967295#64 < s.regs 6 := by with_reducible assumption
         have hq32 : 2 ^ 32 ≤ (s.regs 6).toNat := by
           have := BitVec.lt_def.mp hA; simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this; omega
         have hgt := kbig_gt hv hut hun hq32
         have hq0 : 0 < (s.regs 6).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 6).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 2).toNat) (b := (s.regs 5).toNat) (by omega)
         have hs := sub1_mul (s.regs 6).toNat (s.regs 5).toNat hq0
         bv_nat
         try simp only [hq1, hr1, Nat.reducePow] at *
         first
           | safe omega
           | (have hbr := kbreak_le (un := (s.regs 3).toNat) (q := (s.regs 6).toNat - 1) (ut := (s.regs 9).toNat)
                (rhat := (s.regs 2).toNat + (s.regs 5).toNat) hv (by omega)
                (by omega) (by omega) (by omega) hvn0
              try simp only [Nat.reducePow] at hbr
              safe omega))
      | (have hB1 : s.regs 6 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hB2 : s.regs 2 <<< 32 ||| s.regs 3 < s.regs 6 * s.regs 0 := by with_reducible_and_instances assumption
         have ht := ktest_true_bv hB1 hvn0 hrh hun hB2
         have hgt := ktest_gt hv hinv ht
         have hq0 : 0 < (s.regs 6).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 6).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 2).toNat) (b := (s.regs 5).toNat) (by omega)
         have hs := sub1_mul (s.regs 6).toNat (s.regs 5).toNat hq0
         bv_nat
         try simp only [hq1, hr1, Nat.reducePow] at *
         first
           | safe omega
           | (have hbr := kbreak_le (un := (s.regs 3).toNat) (q := (s.regs 6).toNat - 1) (ut := (s.regs 9).toNat)
                (rhat := (s.regs 2).toNat + (s.regs 5).toNat) hv (by omega)
                (by omega) (by omega) (by omega) hvn0
              try simp only [Nat.reducePow] at hbr
              safe omega))
      | (have hB1 : s.regs 6 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hC : s.regs 6 * s.regs 0 ≤ s.regs 2 <<< 32 ||| s.regs 3 := by with_reducible_and_instances assumption
         have ht := ktest_false_bv hB1 hvn0 hrh hun hC
         have hle := ktest_le hv (by omega : 0 < (s.regs 5).toNat) hinv ht
         bv_nat
         try simp only [Nat.reducePow] at *
         safe omega))

-- cut point e + 359
theorem vc_359 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 359) := by
  vc_goal [spec, ann]
  div_cut
  all_goals (
    have hq1 : (s.regs 6).toNat = ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) /
        (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := by with_reducible assumption
    have hv : (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat =
        (s.regs 5).toNat * 2 ^ 32 + (s.regs 0).toNat := by with_reducible assumption
    have hut : (s.regs 9).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := by
      with_reducible assumption
    have hun : (s.regs 3).toNat < 2 ^ 32 := by with_reducible assumption
    have hun0 : (s.regs 1).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn1 : 2 ^ 31 ≤ (s.regs 5).toNat := by with_reducible assumption
    have hvn1' : (s.regs 5).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn0 : (s.regs 0).toNat < 2 ^ 32 := by with_reducible assumption
    have hvl := (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).isLt
    have hvpos : 0 < (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := by omega
    have hX := un21_eq hq1 hvpos hut hun hvl
    have hR0 := rhat0_eq (vn1 := (s.regs 5).toNat) hq1 hvpos hut hun hvl
    try simp only [hR0, hX, Nat.mod_add_div']
    all_goals (
      have hXv : ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) %
          (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat <
          (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := Nat.mod_lt _ hvpos
      have hX64 : ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) %
          (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat < 18446744073709551616 := by omega
      have hrh := rhat_add (vn1 := (s.regs 5).toNat) hX64
      try simp only [hrh]
      have hge := kge (ut := ((s.regs 9).toNat * 2 ^ 32 + (s.regs 3).toNat) %
          (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat) hv (by omega) hun0
      have hle := kle (un := (s.regs 1).toNat) hv hvn1 hvn0 hXv
      have hdig := kdig hv hut hun
      first
        | exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
        | (try simp only [Nat.reducePow] at *
           safe omega)
        | (rw [hq1]; exact glob_step hvpos ‹_›)
        | (rw [← glob_mod]; with_reducible assumption)))

-- cut point e + 374
theorem vc_374 : CutVC Builtins.Generated.Code.umodti3.prog e₀ spec (ann e₀) (e₀ + 374) := by
  vc_goal [spec, ann]
  div_cut
  all_goals (
    have hv : (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat = (s.regs 5).toNat * 2 ^ 32 + (s.regs 0).toNat := by with_reducible assumption
    have hut : (s.regs 9).toNat < (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := by with_reducible assumption
    have hun : (s.regs 1).toNat < 2 ^ 32 := by with_reducible assumption
    have hrh : (s.regs 7).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn1 : 2 ^ 31 ≤ (s.regs 5).toNat := by with_reducible assumption
    have hvn1' : (s.regs 5).toNat < 2 ^ 32 := by with_reducible assumption
    have hvn0 : (s.regs 0).toNat < 2 ^ 32 := by with_reducible assumption
    have hinv : (s.regs 7).toNat + (s.regs 6).toNat * (s.regs 5).toNat = (s.regs 9).toNat := by with_reducible assumption
    have hqge : ((s.regs 9).toNat * 2 ^ 32 + (s.regs 1).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat ≤ (s.regs 6).toNat := by
      with_reducible assumption
    have hqle : (s.regs 6).toNat ≤ ((s.regs 9).toNat * 2 ^ 32 + (s.regs 1).toNat) / (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat + 2 := by
      with_reducible assumption
    have hs : (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat < 64 := by with_reducible assumption
    have hrem : Nv s0 % Dv s0 * 2 ^ (readLE s.mem (s0.regs 10 + 18446744073709551600#64) 8).toNat =
        ((s.regs 9).toNat * 4294967296 + (s.regs 1).toNat) % (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := by
      with_reducible assumption
    have hvl := (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).isLt
    have hvpos : 0 < (readLE s.mem (s0.regs 10 + 18446744073709551608#64) 8).toNat := by omega
    have hdig := kdig (ut := (s.regs 9).toNat) (un := (s.regs 1).toNat) hv hut hun
    have hq64 := (s.regs 6).isLt
    first
      | (have hA : 4294967295#64 < s.regs 6 := by with_reducible assumption
         have hq32 : 2 ^ 32 ≤ (s.regs 6).toNat := by
           have := BitVec.lt_def.mp hA; simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this; omega
         have hgt := kbig_gt hv hut hun hq32
         have hq0 : 0 < (s.regs 6).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 6).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 7).toNat) (b := (s.regs 5).toNat) (by omega)
         have hs1 := sub1_mul (s.regs 6).toNat (s.regs 5).toNat hq0
         have hut' : (s.regs 7).toNat + (s.regs 5).toNat + ((s.regs 6).toNat - 1) * (s.regs 5).toNat =
             (s.regs 9).toNat := by omega
         first
           | (have hq0v : (s.regs 6 + 18446744073709551615#64).toNat = (s.regs 6).toNat - 1 := by
                rw [Sbpf.toNat_add']; simp only [BitVec.toNat_ofNat, Nat.reduceMod]; exact hq1
              have hbr := kbreak_le (un := (s.regs 1).toNat) (q := (s.regs 6).toNat - 1) (ut := (s.regs 9).toNat)
                (rhat := (s.regs 7).toNat + (s.regs 5).toNat) hv (by omega) hut'
                (by bv_nat; omega) (by omega) hvn0
              refine du_mod_post s0 ?_ hvpos hut hun hs hrem
              rw [hq0v]
              simp only [Nat.reducePow] at hbr hgt ⊢
              omega)
           | (bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              first | done | safe omega)
           | (have hbr := kbreak_le (un := (s.regs 1).toNat) (q := (s.regs 6).toNat - 1) (ut := (s.regs 9).toNat)
                (rhat := (s.regs 7).toNat + (s.regs 5).toNat) hv (by omega) hut'
                (by bv_nat; omega) (by omega) hvn0
              bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              first | done | safe omega))
      | (have hB1 : s.regs 6 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hB2 : s.regs 7 <<< 32 ||| s.regs 1 < s.regs 6 * s.regs 0 := by with_reducible_and_instances assumption
         have ht := ktest_true_bv hB1 hvn0 hrh hun hB2
         have hgt := ktest_gt hv hinv ht
         have hq0 : 0 < (s.regs 6).toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
         have hq1 := qdec (q := (s.regs 6).toNat) hq0 hq64
         have hr1 := add_nowrap (a := (s.regs 7).toNat) (b := (s.regs 5).toNat) (by omega)
         have hs1 := sub1_mul (s.regs 6).toNat (s.regs 5).toNat hq0
         have hut' : (s.regs 7).toNat + (s.regs 5).toNat + ((s.regs 6).toNat - 1) * (s.regs 5).toNat =
             (s.regs 9).toNat := by omega
         first
           | (have hq0v : (s.regs 6 + 18446744073709551615#64).toNat = (s.regs 6).toNat - 1 := by
                rw [Sbpf.toNat_add']; simp only [BitVec.toNat_ofNat, Nat.reduceMod]; exact hq1
              have hbr := kbreak_le (un := (s.regs 1).toNat) (q := (s.regs 6).toNat - 1) (ut := (s.regs 9).toNat)
                (rhat := (s.regs 7).toNat + (s.regs 5).toNat) hv (by omega) hut'
                (by bv_nat; omega) (by omega) hvn0
              refine du_mod_post s0 ?_ hvpos hut hun hs hrem
              rw [hq0v]
              simp only [Nat.reducePow] at hbr hgt ⊢
              omega)
           | (bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              first | done | safe omega)
           | (have hbr := kbreak_le (un := (s.regs 1).toNat) (q := (s.regs 6).toNat - 1) (ut := (s.regs 9).toNat)
                (rhat := (s.regs 7).toNat + (s.regs 5).toNat) hv (by omega) hut'
                (by bv_nat; omega) (by omega) hvn0
              bv_nat
              try simp only [hq1, hr1, hut', Nat.reducePow] at *
              first | done | safe omega))
      | (have hB1 : s.regs 6 ≤ 4294967295#64 := by with_reducible_and_instances assumption
         have hC : s.regs 6 * s.regs 0 ≤ s.regs 7 <<< 32 ||| s.regs 1 := by with_reducible_and_instances assumption
         have ht := ktest_false_bv hB1 hvn0 hrh hun hC
         have hle := ktest_le hv (by omega : 0 < (s.regs 5).toNat) hinv ht
         refine du_mod_post s0 ?_ hvpos hut hun hs hrem
         simp only [Nat.reducePow] at hle hqge ⊢
         omega))

end Builtins.Umodti3
