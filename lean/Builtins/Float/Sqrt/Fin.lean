import Builtins.Float.Sqrt.Impl
import Builtins.Float.SqrtMath

/-!
# `sqrt`: the Karatsuba step and the packing in `BitVec 64`

`sqrtFin_spec`: for `2^52 ≤ h < 2^54`, `sqrtFin h (sqrtNewtonBV h) e1` (the bytecode from
`e + 56` on) is `(e1 / 2)·2^52 + 511·2^52 + F` (mod `2^64`), where `F` is the integer
nearest `√(h·2^52)`: `(2F - 1)² < 4·h·2^52 < (2F + 1)²`. Every intermediate value is
small, so the `BitVec` operations are the `Nat`/`Int` ones of `sqrt_karatsuba`
(`Builtins/Float/SqrtMath.lean`), and the signed comparison `s <ₛ r` is `s < r`.
-/

namespace Builtins.Float

/-- The bytecode's exponent mask: `(e1 << 51) & 0xfff0000000000000 = (e1 >> 1) << 52`. -/
theorem sqrt_exp_mask (e1 : BitVec 64) :
    (e1 <<< 51 &&& 0xfff0000000000000#64) = (e1 >>> 1) <<< 52 := by
  have key : ∀ j : Fin 64, Nat.testBit 0xfff0000000000000 j.val = decide (52 ≤ j.val) := by
    decide
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  rw [BitVec.getElem_eq_testBit_toNat (0xfff0000000000000#64), BitVec.toNat_ofNat,
    show 0xfff0000000000000 % 2 ^ 64 = 0xfff0000000000000 by decide, key ⟨i, hi⟩]
  by_cases h52 : 52 ≤ i
  · simp [h52, show ¬ i < 51 by omega, show ¬ i < 52 by omega, show 1 + (i - 52) = i - 51 by omega,
      BitVec.getLsbD_eq_getElem (show i - 51 < 64 by omega)]
  · simp [h52, show i < 52 by omega]

/-- The `Int` value of a `BitVec 64` holding a small integer. -/
theorem sqrt_toInt_of_lt (x : BitVec 64) (h : x.toNat < 2 ^ 63) : x.toInt = x.toNat :=
  BitVec.toInt_eq_toNat_of_lt (by omega)

/-- Rounding by the remainder: from `N = s² + r` with `-s < r ≤ 3s + 2`, the integer
nearest `√N` is `s + [s < r]`, i.e. `(2F - 1)² < 4N < (2F + 1)²`. -/
theorem sqrt_round_rem {N s r : Int} (hid : N = s * s + r) (h1 : 0 < r + s) (h2 : r ≤ 3 * s + 2) :
    let F := s + (if s < r then 1 else 0)
    (2 * F - 1) * (2 * F - 1) < 4 * N ∧ 4 * N < (2 * F + 1) * (2 * F + 1) := by
  intro F
  by_cases hc : s < r
  · have : F = s + 1 := by simp only [F, hc, ite_true]
    rw [this, hid]; constructor <;> grind
  · have : F = s := by simp only [F, hc, ite_false]; omega
    rw [this, hid]; constructor <;> grind

/-- The packing of `sqrtFin`: from the root `S` and remainder `Rr` of the Karatsuba step
(`h·2^52 = S² + Rr`, `-S < Rr ≤ 3S + 2`) in `s`, `r`, the result is
`(e1 / 2)·2^52 + 511·2^52 + F` with `F = S + [S < Rr]` the integer nearest `√(h·2^52)`. -/
theorem sqrt_final (s r e1 : BitVec 64) (S Rr : Int) (H : Nat) (hsi : s.toInt = S)
    (hri : r.toInt = Rr) (hS0 : 1 ≤ S) (hsn : s.toNat = S.toNat)
    (kid : (H : Int) * 4503599627370496 = S * S + Rr) (k1 : 0 < Rr + S) (k2 : Rr ≤ 3 * S + 2) :
    ∃ F G : Nat, G + 1 = 2 * F ∧ G * G < 4 * (H * 2 ^ 52) ∧
      4 * (H * 2 ^ 52) < (G + 2) * (G + 2) ∧
      ((e1 <<< 51) &&& 0xfff0000000000000#64) + s + (if s.slt r then 1#64 else 0#64) +
          0x1ff0000000000000#64 = BitVec.ofNat 64 (e1.toNat / 2 * 2 ^ 52 + 511 * 2 ^ 52 + F) := by
  have hslt : s.slt r = decide (S < Rr) := by
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, hsi, hri, decide_eq_true_iff]
  have hround := sqrt_round_rem (N := (H : Int) * 4503599627370496) kid k1 k2
  have hHN : ((4 * (H * 2 ^ 52) : Nat) : Int) = 4 * ((H : Int) * 4503599627370496) := by
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  generalize (H : Int) * 4503599627370496 = NI at *
  have hSt : ((S.toNat : Nat) : Int) = S := Int.toNat_of_nonneg (by omega)
  generalize S.toNat = Sn at *
  -- `F = Sn + c`, `G = 2F - 1`, as naturals
  have key : ∀ c : Nat, c ≤ 1 →
      (2 * ((Sn + c : Nat) : Int) - 1) * (2 * ((Sn + c : Nat) : Int) - 1) < 4 * NI →
      4 * NI < (2 * ((Sn + c : Nat) : Int) + 1) * (2 * ((Sn + c : Nat) : Int) + 1) →
      ((2 * (Sn + c) - 1) * (2 * (Sn + c) - 1) < 4 * (H * 2 ^ 52)) ∧
      (4 * (H * 2 ^ 52) < (2 * (Sn + c) - 1 + 2) * (2 * (Sn + c) - 1 + 2)) := by
    intro c _ a b
    have hpos : 1 ≤ 2 * (Sn + c) := by omega
    have e1 : ((2 * (Sn + c) - 1 : Nat) : Int) = 2 * ((Sn + c : Nat) : Int) - 1 := by omega
    have e2 : ((2 * (Sn + c) - 1 + 2 : Nat) : Int) = 2 * ((Sn + c : Nat) : Int) + 1 := by omega
    constructor
    · have : (((2 * (Sn + c) - 1) * (2 * (Sn + c) - 1) : Nat) : Int) <
          ((4 * (H * 2 ^ 52) : Nat) : Int) := by
        rw [hHN, Int.natCast_mul (2 * (Sn + c) - 1), e1]; exact a
      exact_mod_cast this
    · have : ((4 * (H * 2 ^ 52) : Nat) : Int) <
          (((2 * (Sn + c) - 1 + 2) * (2 * (Sn + c) - 1 + 2) : Nat) : Int) := by
        rw [hHN, Int.natCast_mul (2 * (Sn + c) - 1 + 2), e2]; exact b
      exact_mod_cast this
  rw [sqrt_exp_mask, hslt]
  have hA : (e1 >>> 1) <<< 52 = BitVec.ofNat 64 (e1.toNat / 2 * 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq, Nat.pow_one, BitVec.toNat_ofNat]
  have hs : s = BitVec.ofNat 64 Sn := by
    apply BitVec.eq_of_toNat_eq; rw [hsn, BitVec.toNat_ofNat]
    have := s.isLt; rw [hsn] at this; exact (Nat.mod_eq_of_lt this).symm
  have hC : (0x1ff0000000000000#64 : BitVec 64) = BitVec.ofNat 64 (511 * 2 ^ 52) := rfl
  rw [hA, hs, hC]
  generalize e1.toNat / 2 = E
  by_cases hc : S < Rr
  · simp only [hc, ite_true] at hround
    have hF : ((Sn + 1 : Nat) : Int) = S + 1 := by omega
    rw [← hF] at hround
    obtain ⟨g1, g2⟩ := key 1 (by omega) hround.1 hround.2
    refine ⟨Sn + 1, 2 * (Sn + 1) - 1, by omega, g1, g2, ?_⟩
    simp only [decide_eq_true hc, ↓reduceIte]
    rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    congr 1; omega
  · simp only [hc, ite_false] at hround
    have hF : ((Sn + 0 : Nat) : Int) = S + 0 := by omega
    rw [← hF] at hround
    obtain ⟨g1, g2⟩ := key 0 (by omega) hround.1 hround.2
    refine ⟨Sn + 0, 2 * (Sn + 0) - 1, by omega, g1, g2, ?_⟩
    simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
    congr 1; omega

theorem sqrtFin_spec (h e1 : BitVec 64) (hH1 : 2 ^ 52 ≤ h.toNat) (hH2 : h.toNat < 2 ^ 54) :
    ∃ F G : Nat, G + 1 = 2 * F ∧ G * G < 4 * (h.toNat * 2 ^ 52) ∧
      4 * (h.toNat * 2 ^ 52) < (G + 2) * (G + 2) ∧
      sqrtFin h (sqrtNewtonBV h) e1 = BitVec.ofNat 64 (e1.toNat / 2 * 2 ^ 52 + 511 * 2 ^ 52 + F) := by
  -- the integer root `x` and Newton's `y ∈ {x, x + 1}`
  generalize hHd : h.toNat = H at *
  have hb := sqrt_binade (n := H) (j := 26) (by omega) (by omega)
  have hx1 := Nat.sqrt_le H
  have hx2 := Nat.lt_succ_sqrt H
  simp only [Nat.succ_eq_add_one] at hx2
  generalize hxd : Nat.sqrt H = x at *
  have hy := sqrtY3_bounds hx1 hx2 (by omega) (by omega)
  have hY := (sqrtNewtonBV_spec h).2
  have hD := sqrtNewtonBV_den h
  rw [hHd] at hY hD
  generalize hyd : sqrtY3 H = y at *
  have hxx : x * x ≤ 134217728 * 134217728 := Nat.mul_self_le_mul_self (by omega)
  have hyy : y * y ≤ 134217728 * 134217728 := Nat.mul_self_le_mul_self (by omega)
  have hyy' : y * y ≤ H + 2 * y := by
    rcases (show y = x ∨ y = x + 1 by omega) with e | e <;> rw [e]
    · omega
    · have : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
      omega
  have hR4 : H + 2 * y - y * y ≤ 4 * x := by
    rcases (show y = x ∨ y = x + 1 by omega) with e | e <;> rw [e]
    · have : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
      omega
    · have : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by grind
      omega
  dsimp only [sqrtFin]
  generalize sqrtNewtonBV h >>> 1 = Y at hY ⊢
  generalize sqrtNewtonBV h &&& 0xfffffffffffffffe#64 = D at hD ⊢
  -- `num = R·2^26`, `q1`, `u`
  have hYY : (Y * Y).toNat = y * y := by
    rw [BitVec.toNat_mul, hY]; exact Nat.mod_eq_of_lt (by omega)
  have hDh : (D + h).toNat = 2 * y + H := by
    rw [BitVec.toNat_add, hD, hHd]; exact Nat.mod_eq_of_lt (by omega)
  have hR : (D + h - Y * Y).toNat = H + 2 * y - y * y := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hYY, hDh]; omega), hYY, hDh]; omega
  generalize hRd : H + 2 * y - y * y = R at *
  have hnum : ((D + h - Y * Y) <<< 26).toNat = R * 67108864 := by
    rw [BitVec.toNat_shiftLeft, hR, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  generalize (D + h - Y * Y) <<< 26 = num at *
  have hq1 : (num / D).toNat = R * 67108864 / (2 * y) := by rw [BitVec.toNat_udiv, hnum, hD]
  have hq1le : R * 67108864 / (2 * y) ≤ R * 67108864 := Nat.div_le_self _ _
  have hdm := Nat.div_add_mod (R * 67108864) (2 * y)
  generalize hq1d : R * 67108864 / (2 * y) = q1n at *
  generalize hud : R * 67108864 % (2 * y) = un at *
  have hDq : (D * (num / D)).toNat = 2 * y * q1n := by
    rw [BitVec.toNat_mul, hD, hq1]; exact Nat.mod_eq_of_lt (by omega)
  have hu : (num - D * (num / D)).toNat = un := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hDq, hnum]; omega), hDq, hnum]; omega
  generalize num / D = q1 at *
  generalize num - D * q1 = u at *
  -- the Karatsuba facts, and `q1 ≤ 2B`, `u < 2y`
  obtain ⟨kid, k1, k2⟩ := sqrt_karatsuba (H := H) (x := x) (y := y) hx1 hx2 (by omega) hy.1 hy.2
    hRd.symm hq1d.symm hud.symm
  have hun : un < 2 * y := by rw [← hud]; exact Nat.mod_lt _ (by omega)
  have hq1B : q1n ≤ 2 * 67108864 := by
    have a : 2 * y * q1n ≤ 2 * y * (2 * 67108864) := by
      have : R * 67108864 ≤ 4 * y * 67108864 := Nat.mul_le_mul_right _ (by omega)
      omega
    exact Nat.le_of_mul_le_mul_left a (by omega)
  -- the signed values
  have hq1i : q1.toInt = q1n := by rw [sqrt_toInt_of_lt _ (by omega), hq1]
  have hCi : (0xfffffffffc000000#64 : BitVec 64).toInt = -67108864 := by decide
  have hqi : (q1 + 0xfffffffffc000000#64).toInt = (q1n : Int) - 67108864 := by
    rw [BitVec.toInt_add, hq1i, hCi]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hYs : (Y <<< 26).toNat = y * 67108864 := by
    rw [BitVec.toNat_shiftLeft, hY, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hYi : (Y <<< 26).toInt = (y : Int) * 67108864 := by
    rw [sqrt_toInt_of_lt _ (by omega), hYs, Int.natCast_mul]; rfl
  have hus : (u <<< 26).toNat = un * 67108864 := by
    rw [BitVec.toNat_shiftLeft, hu, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
  have hui : (u <<< 26).toInt = (un : Int) * 67108864 := by
    rw [sqrt_toInt_of_lt _ (by omega), hus, Int.natCast_mul]; rfl
  generalize q1 + 0xfffffffffc000000#64 = q at *
  have hqv1 : -67108864 ≤ (q1n : Int) - 67108864 ∧ (q1n : Int) - 67108864 ≤ 67108864 := by omega
  have hqq : ((q1n : Int) - 67108864) * ((q1n : Int) - 67108864) ≤ 67108864 * 67108864 := by
    by_cases h0 : 0 ≤ (q1n : Int) - 67108864
    · exact Int.mul_le_mul hqv1.2 hqv1.2 h0 (by decide)
    · have := Int.mul_le_mul (Int.neg_le_neg hqv1.1) (Int.neg_le_neg hqv1.1) (by omega) (by decide)
      rw [Int.neg_mul_neg] at this; simpa using this
  have hqq0 : 0 ≤ ((q1n : Int) - 67108864) * ((q1n : Int) - 67108864) := by
    have := Int.sq_nonneg ((q1n : Int) - 67108864); rwa [Int.pow_succ, Int.pow_one] at this
  have hsi : ((Y <<< 26) + q).toInt = (y : Int) * 67108864 + ((q1n : Int) - 67108864) := by
    rw [BitVec.toInt_add, hYi, hqi]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hqqi : (q * q).toInt = ((q1n : Int) - 67108864) * ((q1n : Int) - 67108864) := by
    rw [BitVec.toInt_mul, hqi]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hri : ((u <<< 26) - q * q).toInt =
      (un : Int) * 67108864 - ((q1n : Int) - 67108864) * ((q1n : Int) - 67108864) := by
    rw [BitVec.toInt_sub, hui, hqqi]; exact Int.bmod_eq_of_le (by omega) (by omega)
  -- name the root `S` and the remainder `Rr` of the Karatsuba step
  generalize hSd : (y : Int) * 67108864 + ((q1n : Int) - 67108864) = S at *
  generalize hRrd : (un : Int) * 67108864 - ((q1n : Int) - 67108864) * ((q1n : Int) - 67108864) = Rr at *
  have hslt : ((Y <<< 26) + q).slt ((u <<< 26) - q * q) = decide (S < Rr) := by
    rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, hsi, hri, decide_eq_true_iff]
  have hS0 : (0 : Int) ≤ S := by omega
  have hsn : ((Y <<< 26) + q).toNat = S.toNat := by
    have := BitVec.toInt_eq_toNat_cond ((Y <<< 26) + q)
    rw [hsi] at this; split at this <;> omega
  exact sqrt_final _ _ e1 S Rr H hsi hri (by omega) hsn kid k1 k2

end Builtins.Float
