import Builtins.Float.Sqrtf.Impl
import Builtins.Float.Sqrt.Fin

/-!
# `sqrtf`: the tail in `BitVec 64`

`sqrtfTail_spec`: for `2^52 ≤ H < 2^54` (`H` the significand after the parity shift) with
`64 ∣ H`, `sqrtfTail` is `(e1 / 2)·2^23 + 63·2^23 + F` (mod `2^64`), where `F` is the integer
nearest `√(H / 64)`: Newton's `y` (`⌊√H⌋` or one more, `sqrtY3_bounds`) minus the
correction is `x = ⌊√H⌋`, and `F = (x + 4) / 8` (`sqrtf_round`).
-/

namespace Builtins.Float

/-- The bytecode's exponent mask: `(e1 << 22) & ~(2^23 - 1) = (e1 >> 1) << 23`. -/
theorem sqrtf_exp_mask (e1 : BitVec 64) :
    (e1 <<< 22 &&& 0xffffffffff800000#64) = (e1 >>> 1) <<< 23 := by
  have key : ∀ j : Fin 64, Nat.testBit 0xffffffffff800000 j.val = decide (23 ≤ j.val) := by
    decide
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  rw [BitVec.getElem_eq_testBit_toNat (0xffffffffff800000#64), BitVec.toNat_ofNat,
    show 0xffffffffff800000 % 2 ^ 64 = 0xffffffffff800000 by decide, key ⟨i, hi⟩]
  by_cases h23 : 23 ≤ i
  · simp [h23, show ¬ i < 22 by omega, show ¬ i < 23 by omega, show 1 + (i - 23) = i - 22 by omega,
      BitVec.getLsbD_eq_getElem (show i - 22 < 64 by omega)]
  · simp [h23, show i < 23 by omega]

/-- Rounding `√N` from `x = ⌊√(64N)⌋`: `F = (x + 4) / 8` is the integer nearest `√N`. -/
theorem sqrtf_round {N x : Nat} (h1 : x * x ≤ 64 * N) (h2 : 64 * N < (x + 1) * (x + 1))
    (hx : 4 ≤ x) :
    (2 * ((x + 4) / 8) - 1) * (2 * ((x + 4) / 8) - 1) < 4 * N ∧
      4 * N < (2 * ((x + 4) / 8) - 1 + 2) * (2 * ((x + 4) / 8) - 1 + 2) := by
  have hF := Nat.div_add_mod (x + 4) 8
  have hr := Nat.mod_lt (x + 4) (show 0 < 8 by decide)
  generalize (x + 4) / 8 = F at *
  generalize (x + 4) % 8 = c at *
  have hF1 : 1 ≤ F := by omega
  have eG : 2 * F - 1 + 2 = 2 * F + 1 := by omega
  rw [eG]
  -- `8F - 4 ≤ x < 8F + 4`
  constructor
  · -- `(8F - 4)² ≤ x² ≤ 64N`, and `4N` is not the odd square `(2F - 1)²`
    have a : (8 * F - 4) * (8 * F - 4) ≤ x * x := Nat.mul_self_le_mul_self (by omega)
    have b : (8 * F - 4) * (8 * F - 4) = 16 * ((2 * F - 1) * (2 * F - 1)) := by
      have : 8 * F - 4 = 4 * (2 * F - 1) := by omega
      rw [this]; grind
    have c' : (2 * F - 1) * (2 * F - 1) ≤ 4 * N := by omega
    have odd : (2 * F - 1) * (2 * F - 1) % 2 = 1 := by
      have : 2 * F - 1 = 2 * (F - 1) + 1 := by omega
      rw [this, Nat.mul_mod, Nat.add_mod]; simp
    omega
  · have a : (x + 1) * (x + 1) ≤ (8 * F + 4) * (8 * F + 4) := Nat.mul_self_le_mul_self (by omega)
    have b : (8 * F + 4) * (8 * F + 4) = 16 * ((2 * F + 1) * (2 * F + 1)) := by grind
    omega

theorem sqrtfTail_spec (h0 e1 : BitVec 64)
    (hH1 : 2 ^ 52 ≤ (h0 <<< (e1.toNat % 2 % 64)).toNat)
    (hH2 : (h0 <<< (e1.toNat % 2 % 64)).toNat < 2 ^ 54)
    (h64 : (h0 <<< (e1.toNat % 2 % 64)).toNat % 64 = 0) :
    ∃ F G : Nat, G + 1 = 2 * F ∧ G * G < 4 * ((h0 <<< (e1.toNat % 2 % 64)).toNat / 64) ∧
      4 * ((h0 <<< (e1.toNat % 2 % 64)).toNat / 64) < (G + 2) * (G + 2) ∧
      sqrtfTail h0 e1 = BitVec.ofNat 64 (e1.toNat / 2 * 2 ^ 23 + 63 * 2 ^ 23 + F) := by
  unfold sqrtfTail
  generalize h0 <<< (e1.toNat % 2 % 64) = h at *
  generalize hHd : h.toNat = H at *
  have hb := sqrt_binade (n := H) (j := 26) (by omega) (by omega)
  have hx1 := Nat.sqrt_le H
  have hx2 := Nat.lt_succ_sqrt H
  simp only [Nat.succ_eq_add_one] at hx2
  generalize hxd : Nat.sqrt H = x at *
  have hy := sqrtY3_bounds hx1 hx2 (by omega) (by omega)
  have hY := (sqrtNewtonBV_spec h).2
  rw [hHd] at hY
  dsimp only
  generalize sqrtY3 H = y at *
  generalize sqrtNewtonBV h >>> 1 = Y at *
  have hyy : y * y ≤ 134217728 * 134217728 := Nat.mul_self_le_mul_self (by omega)
  have hYY : (Y * Y).toNat = y * y := by
    rw [BitVec.toNat_mul, hY]; exact Nat.mod_eq_of_lt (by omega)
  -- the corrected root is `x`
  have hx' : (Y - (if h < Y * Y then 1#64 else 0#64)).toNat = x := by
    rcases (show y = x ∨ y = x + 1 by omega) with e | e
    · have : ¬ h < Y * Y := by
        rw [BitVec.lt_def, hYY, hHd, e]; omega
      rw [ite_eq_right this, BitVec.sub_zero, hY, e]
    · have : h < Y * Y := by
        rw [BitVec.lt_def, hYY, hHd, e]; omega
      rw [ite_eq_left this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hY]; simp; omega), hY, e]
      simp
  have hF : ((Y - (if h < Y * Y then 1#64 else 0#64) + 4#64) >>> 3).toNat = (x + 4) / 8 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, hx', Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  generalize (Y - (if h < Y * Y then 1#64 else 0#64) + 4#64) >>> 3 = R at *
  have hN : x * x ≤ 64 * (H / 64) ∧ 64 * (H / 64) < (x + 1) * (x + 1) := by omega
  obtain ⟨g1, g2⟩ := sqrtf_round hN.1 hN.2 (by omega)
  refine ⟨(x + 4) / 8, 2 * ((x + 4) / 8) - 1, by omega, g1, g2, ?_⟩
  rw [sqrtf_exp_mask]
  have hA : (e1 >>> 1) <<< 23 = BitVec.ofNat 64 (e1.toNat / 2 * 2 ^ 23) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat]
  have hR : R = BitVec.ofNat 64 ((x + 4) / 8) := by
    apply BitVec.eq_of_toNat_eq; rw [hF, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hC : (0x1f800000#64 : BitVec 64) = BitVec.ofNat 64 (63 * 2 ^ 23) := rfl
  rw [hA, hR, hC, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  congr 1; omega

end Builtins.Float
