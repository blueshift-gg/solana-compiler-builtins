import Builtins.Float.Cbrtf.Steps

/-!
# `cbrtf`: the tail in `BitVec 64`

`cbrtfTail_spec`: for `2^39 ≤ w < 2^42` and `q ≤ 92`, `cbrtfTail w q x` is
`(q + 76)·2^23 + F` plus the sign bit of `x`, where `F` is the integer nearest
`∛(w·2^30)`: Newton's `y` is `⌊∛w⌋` or one more (`cbrtY3_bounds`), the last step from
`y·2^11` lands on `X = ⌊∛(w·2^33)⌋` or one more (`cbrt_final`), the sign of
`(w << 33) - z³` (exact mod `2^64`: it is below `2^52` either way) takes the excess off,
and `F = (X + 1) / 2` (`cbrt_round`).
-/

namespace Builtins.Float

open Ieee754.Binary64 (icbrt)

/-- `x.sshiftRight 63`: all ones if bit 63 is set, else zero. -/
theorem cbrtf_sshiftRight63 (d : BitVec 64) :
    (d.sshiftRight 63).toNat = if 2 ^ 63 ≤ d.toNat then 2 ^ 64 - 1 else 0 := by
  rw [BitVec.toNat_sshiftRight, BitVec.msb_eq_decide]
  have := d.isLt
  by_cases h : 2 ^ 63 ≤ d.toNat
  · simp only [h, decide_true, ↓reduceIte, Nat.shiftRight_eq_div_pow]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.shiftRight_eq_div_pow]; omega

/-- The sign bit of the argument register. -/
theorem cbrtf_sign_and (a : Nat) :
    a &&& 2147483648 = if 2 ^ 31 ≤ a % 2 ^ 32 then 2 ^ 31 else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (2147483648 : Nat) = 2 ^ 31 from rfl, Nat.testBit_two_pow]
  by_cases hi : i = 31
  · subst hi
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split
    · rw [Nat.testBit_two_pow]; simp only [decide_true, Bool.and_true, decide_eq_true_eq]; omega
    · simp only [decide_true, Bool.and_true, Nat.zero_testBit, decide_eq_false_iff_not]; omega
  · have : decide (31 = i) = false := by simp; omega
    rw [this, Bool.and_false]
    split
    · rw [Nat.testBit_two_pow]; simp; omega
    · simp

theorem cbrtf_cube_scale (a c : Nat) : a * c * (a * c) * (a * c) = c * c * c * (a * a * a) := by
  grind

/-- The correction on the residues mod `2^64`: with `D = W - Z³` (`Z = X` or `X + 1`,
`|D| < 2^63`), `Z` plus the sign mask of `D mod 2^64` is `X`. -/
theorem cbrtf_corr {W C X Z : Nat} (hZ : Z = X ∨ Z = X + 1) (hZ64 : Z < 18446744073709551616)
    (h1 : Z = X → C ≤ W ∧ W - C < 9223372036854775808)
    (h2 : Z = X + 1 → W < C ∧ C - W ≤ 9223372036854775808) :
    (Z + (if 9223372036854775808 ≤ (18446744073709551616 - C % 18446744073709551616 +
        W % 18446744073709551616) % 18446744073709551616 then 18446744073709551615 else 0)) %
      18446744073709551616 = X := by
  rcases hZ with e | e
  · obtain ⟨a, b⟩ := h1 e
    rw [ite_eq_right (by omega)]; omega
  · obtain ⟨a, b⟩ := h2 e
    rw [ite_eq_left (by omega)]; omega

set_option maxRecDepth 10000 in
theorem cbrtfTail_spec (w q x : BitVec 64) (h1 : 549755813888 ≤ w.toNat)
    (h2 : w.toNat < 4398046511104) (hq : q.toNat ≤ 92) :
    ∃ F G : Nat, G + 1 = 2 * F ∧ G * G * G < 8 * (w.toNat * 2 ^ 30) ∧
      8 * (w.toNat * 2 ^ 30) < (G + 2) * (G + 2) * (G + 2) ∧ 2 ^ 23 ≤ F ∧ F ≤ 2 ^ 24 ∧
      cbrtfTail w q x = BitVec.ofNat 64 ((q.toNat + 76) * 2 ^ 23 + F +
        if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then 2 ^ 31 else 0) := by
  generalize hW1 : w.toNat = W1 at *
  -- `⌊∛w⌋` and Newton's `y`
  obtain ⟨x1, x2⟩ := cbrt_icbrt_spec W1
  generalize hx : icbrt W1 = c at x1 x2
  have clo : 8192 ≤ c := by
    apply Nat.le_of_not_lt; intro hlt
    have := cbrt_cube_le (show c + 1 ≤ 8192 by omega); omega
  have chi : c < 16384 := by
    apply Nat.lt_of_not_le; intro hle
    have := cbrt_cube_le hle; omega
  have hy := cbrtY3_bounds x1 x2 clo chi
  have hY := (cbrtfNewton_spec w (hW1 ▸ h1) (hW1 ▸ h2)).2.2.2.2.2.2
  rw [hW1] at hY
  -- `X = ⌊∛W⌋`, `W = w·2^33`, within `2^11` of `y·2^11`
  obtain ⟨X1, X2⟩ := cbrt_icbrt_spec (W1 * 8589934592)
  generalize hXd : icbrt (W1 * 8589934592) = X at X1 X2
  have hXlo : 2048 * c ≤ X := by
    apply Nat.le_of_lt_succ; apply cbrt_lt_of_cube_lt
    have : 2048 * c * (2048 * c) * (2048 * c) = c * c * c * 8589934592 := cbrtf_cube_scale 2048 c
    rw [this]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ x1) X2
  have hXhi : X < 2048 * (c + 1) := by
    apply cbrt_lt_of_cube_lt
    have : 2048 * (c + 1) * (2048 * (c + 1)) * (2048 * (c + 1)) =
        (c + 1) * (c + 1) * (c + 1) * 8589934592 := cbrtf_cube_scale 2048 (c + 1)
    rw [this]; exact Nat.lt_of_le_of_lt X1 (Nat.mul_lt_mul_of_pos_right x2 (Nat.two_pow_pos 33))
  generalize hyd : cbrtY3 W1 = y at hy hY
  have hfin := cbrt_final (Y := y * 2048) X1 X2 (by omega) (by omega) (by omega)
  rw [cbrt_final_step] at hfin
  -- the last step in `BitVec`
  unfold cbrtfTail
  dsimp only
  generalize cbrtfNewton w = Y at hY
  have hyy : (Y * Y).toNat = y * y := by
    rw [BitVec.toNat_mul, hY]; exact Nat.mod_eq_of_lt (by
      have := Nat.mul_lt_mul_of_lt_of_lt (show y < 65536 by omega) (show y < 65536 by omega); omega)
  have hyy0 : 0 < y * y := Nat.mul_pos (by omega) (by omega)
  have hw11 : (w <<< 11).toNat = W1 * 2048 := by
    rw [BitVec.toNat_shiftLeft, hW1, Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  have hy12 : (Y <<< 12).toNat = y * 4096 := by
    rw [BitVec.toNat_shiftLeft, hY, Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  have hdiv : W1 * 2048 / (y * y) ≤ W1 * 2048 := Nat.div_le_self _ _
  have hz : (((Y <<< 12) + (w <<< 11) / (Y * Y)) / 3#64).toNat =
      (y * 4096 + W1 * 2048 / (y * y)) / 3 := by
    rw [BitVec.toNat_udiv, BitVec.toNat_add, hy12, BitVec.toNat_udiv, hw11, hyy]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [Nat.mod_eq_of_lt (by omega)]
  generalize ((Y <<< 12) + (w <<< 11) / (Y * Y)) / 3#64 = z at hz ⊢
  generalize (y * 4096 + W1 * 2048 / (y * y)) / 3 = Z at hz hfin
  -- the correction
  have hX25 : X < 33554432 := by omega
  have hZ3 : (z * z * z).toNat = Z * Z * Z % 2 ^ 64 := by
    rw [BitVec.toNat_mul, BitVec.toNat_mul, hz, Nat.mul_mod, Nat.mod_mod]
    simp only [Nat.reducePow]
    rw [← Nat.mul_mod]
  have hw33 : (w <<< 33).toNat = W1 * 8589934592 % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, hW1, Nat.shiftLeft_eq]
  have hsq : (X + 1) * (X + 1) * (X + 1) = X * X * X + (3 * (X * X) + 3 * X + 1) := by grind
  have hXX : X * X < 33554432 * 33554432 := Nat.mul_lt_mul_of_lt_of_lt hX25 hX25
  have hcorr : (z + ((w <<< 33) - z * z * z).sshiftRight 63).toNat = X := by
    rw [BitVec.toNat_add, cbrtf_sshiftRight63, BitVec.toNat_sub, hZ3, hw33, hz]
    simp only [Nat.reducePow]
    have hX3 : X * X * X < 33554432 * 33554432 * 33554432 :=
      Nat.mul_lt_mul_of_lt_of_lt hXX hX25
    exact cbrtf_corr (C := Z * Z * Z) (by omega) (by omega)
      (fun e => by subst e; omega) (fun e => by subst e; rw [hsq]; omega)
  generalize z + ((w <<< 33) - z * z * z).sshiftRight 63 = z' at hcorr ⊢
  -- rounding and packing
  have hW : W1 * 8589934592 = 8 * (W1 * 2 ^ 30) := by omega
  have hround := cbrt_round X1 X2 (by omega) (by omega)
  rw [hW] at hround
  refine ⟨(X + 1) / 2, 2 * ((X + 1) / 2) - 1, by omega, hround.1, hround.2, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ushiftRight, BitVec.toNat_add, hcorr, BitVec.toNat_and]
  simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow,
    Nat.reduceMod]
  rw [cbrtf_sign_and]
  clear hround hW hsq hXX hZ3 hw33 X1 X2 x1 x2 hXd hx hyd hdiv hyy hfin hz hcorr hw11 hy12 hY hy
    hXlo hXhi
  have hT : (q.toNat * 8388608 % 18446744073709551616 + (X + 1) % 18446744073709551616 / 2) %
      18446744073709551616 + 637534208 = (q.toNat + 76) * 8388608 + (X + 1) / 2 := by omega
  rw [Nat.mod_eq_of_lt (show (q.toNat * 8388608 % 18446744073709551616 +
    (X + 1) % 18446744073709551616 / 2) % 18446744073709551616 + 637534208 < 18446744073709551616 by
    omega), hT]
  split
  · rw [Nat.or_two_pow_eq_add_of_lt (show (q.toNat + 76) * 8388608 + (X + 1) / 2 < 2 ^ 31 by
      simp only [Nat.reducePow]; omega)]
    simp only [Nat.reducePow]; omega
  · rw [Nat.or_zero]; omega

end Builtins.Float
