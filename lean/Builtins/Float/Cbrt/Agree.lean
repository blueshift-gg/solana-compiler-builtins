import Builtins.Float.Cbrt.Tail
import Builtins.Float.Cbrt.Model
import Builtins.Float.Cbrt.Norm
import Builtins.Float.Truncdfsf2Math
import Builtins.Float.CmpLe
import Ieee754.Binary64.MinMax

/-!
# `cbrt`: the transcription agrees with the model (proved)

`cbrtImpl_agrees`: for every argument register `x`, `cbrtImpl x` agrees with
`Binary64.cbrt x` (any quiet NaN where it is NaN).

* A finite nonzero operand (`cbrt64_finite`, shared): if the bytecode's `w ∈ [2^52, 2^55)`
  and `q ≤ 1364` scale the model's significand as `m·2^k = (w·2^104)·8^t` and put its
  exponent field at `q + 1`, then `cbrtTail_spec` and `cbrt64_finite_eq` pack the same sign,
  exponent field and rounded significand.
* A normal operand (`cbrt64_normal`): `w = (2^52 + f)·2^ρ`, `q = (E + 2043) / 3`, `ρ = E mod 3`;
  the model's `k = 165 + (E + 2) mod 3`, so `t = (k - 104 - ρ) / 3`.
* A subnormal one (`cbrt64_subnormal`): `w = f·2^(1 + 3j)`, `q = 681 - j` (`cbrtNorm_spec`),
  `k = 165`, `t = 20 - j`.
* The special operands (`cbrt64_special`): `±0` and `±∞` come back as they are, a NaN quieted.
-/

namespace Builtins.Float

-- `omega` needs a deep recursion on the large constants here.
set_option maxRecDepth 1000000

open Ieee754
open Ieee754.Binary64 (cbrtExtra)

/-- The sign bit of the argument register. -/
theorem cbrt64_sign_and (a : Nat) (ha : a < 2 ^ 64) :
    a &&& 9223372036854775808 = if 2 ^ 63 ≤ a then 2 ^ 63 else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (9223372036854775808 : Nat) = 2 ^ 63 from rfl, Nat.testBit_two_pow]
  by_cases hi : i = 63
  · subst hi
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split
    · rw [Nat.testBit_two_pow]; simp only [decide_true, Bool.and_true, decide_eq_true_eq]; omega
    · simp only [decide_true, Bool.and_true, Nat.zero_testBit, decide_eq_false_iff_not]; omega
  · have : decide (63 = i) = false := by simp; omega
    rw [this, Bool.and_false]
    split
    · rw [Nat.testBit_two_pow]; simp; omega
    · simp

/-- The sign and exponent field the bytecode adds: `q·2^52` plus the sign bit of `x`. -/
theorem cbrt64_top (q x : BitVec 64) (hq : q.toNat < 2048) :
    (q <<< 52 ||| x &&& 0x8000000000000000#64).toNat =
      q.toNat * 2 ^ 52 + Binary64.signBit (Binary64.sign x) := by
  have hq' : q.toNat * 2 ^ 52 < 2 ^ 63 := by simp only [Nat.reducePow]; omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show q.toNat * 2 ^ 52 < 2 ^ 64 by simp only [Nat.reducePow] at *; omega),
    BitVec.toNat_ofNat, show (9223372036854775808 % 2 ^ 64 : Nat) = 9223372036854775808 from rfl,
    cbrt64_sign_and _ x.isLt]
  unfold Binary64.signBit Binary64.sign
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp only [h, decide_true, ↓reduceIte]
    rw [Nat.or_two_pow_eq_add_of_lt hq']
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.or_zero, Nat.add_zero]

theorem cbrt64_N_bounds {W : Nat} (h1 : 4503599627370496 ≤ W) (h2 : W < 36028797018963968) :
    2 ^ 156 ≤ W * 2 ^ 104 ∧ W * 2 ^ 104 < 2 ^ 159 ∧ 8 * (W * 2 ^ 104) = W * 2 ^ 107 := by
  simp only [Nat.reducePow]; omega

theorem cbrt64_hB {D Q : Int} {t : Nat} (h : D - 1 + ((53 + t : Nat) : Int) + 1022 = Q)
    (hQ : 0 ≤ Q) : 1 ≤ D - 1 + ((53 + t : Nat) : Int) + 1023 := by omega

theorem cbrt64_G {F : Nat} (h : 2 ^ 52 ≤ F) : 2 * F - 1 + 1 = 2 * F := by
  simp only [Nat.reducePow] at h; omega

theorem cbrt64_not_nan {S q F : Nat} (hS : S = 0 ∨ S = 2 ^ 63) (hq : q ≤ 1364) (hF : F ≤ 2 ^ 53) :
    ¬ (0x7ff0000000000000 < (S + (q * 2 ^ 52 + F)) % 2 ^ 64 % 2 ^ 63) := by
  simp only [Nat.reducePow] at *; omega

theorem cbrt64_hO {q F : Nat} (hq : q ≤ 1364) (hF : F ≤ 2 ^ 53) :
    ((q : Int)).toNat * 2 ^ 52 + F < 2047 * 2 ^ 52 := by
  simp only [Int.toNat_natCast, Nat.reducePow] at *; omega

/-- A finite nonzero operand, given the bytecode's `w` and `q` and how they scale the
model's significand and exponent. -/
theorem cbrt64_finite (x w q : BitVec 64) {m : Nat} {e : Int}
    (hd : Binary64.decode x = .finite (Binary64.sign x) m e)
    (h1 : 4503599627370496 ≤ w.toNat) (h2 : w.toNat < 36028797018963968) (hq : q.toNat ≤ 1364)
    {t : Nat} (ht : 1 ≤ t)
    (hn : m * 2 ^ (cbrtExtra + ((e - cbrtExtra) % 3).toNat) = (w.toNat * 2 ^ 104) * 8 ^ t)
    (hfield : (e - ((cbrtExtra + ((e - cbrtExtra) % 3).toNat : Nat) : Int)) / 3 - 1 +
      ((53 + t : Nat) : Int) + 1022 = (q.toNat : Int)) :
    Binary64.AgreesQNaN (Binary64.cbrt x) (cbrtTail w q x) := by
  obtain ⟨F, f1, f2, f3, f4, hres⟩ := cbrtTail_spec w q x h1 h2
  rw [cbrt64_top q x (by omega)] at hres
  obtain ⟨hN1, hN2, h8⟩ := cbrt64_N_bounds h1 h2
  have hB := cbrt64_hB hfield (Int.natCast_nonneg _)
  have hO := cbrt64_hO hq f4
  rw [← hfield] at hO
  have g1 : (2 * F - 1) * (2 * F - 1) * (2 * F - 1) < 8 * (w.toNat * 2 ^ 104) := by
    rw [h8]; exact f1
  have g2 : 8 * (w.toNat * 2 ^ 104) < (2 * F - 1 + 2) * (2 * F - 1 + 2) * (2 * F - 1 + 2) := by
    rw [h8]; exact f2
  rw [cbrt64_finite_eq hd ht hn hN1 hN2 (cbrt64_G f3) g1 g2 hB hO, hfield, Int.toNat_natCast]
  have heq : cbrtTail w q x = BitVec.ofNat 64 (Binary64.signBit (Binary64.sign x) +
      (q.toNat * 2 ^ 52 + F)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hres, BitVec.toNat_ofNat, Nat.add_comm (q.toNat * 2 ^ 52), Nat.add_assoc]
  rw [heq]
  unfold Binary64.AgreesQNaN
  have hnn : Binary64.isNaN (BitVec.ofNat 64 (Binary64.signBit (Binary64.sign x) +
      (q.toNat * 2 ^ 52 + F))) = false := by
    apply Bool.eq_false_iff.2; intro h
    rw [isNaN_iff_bits, BitVec.toNat_ofNat] at h
    refine cbrt64_not_nan ?_ hq f4 h
    unfold Binary64.signBit; split <;> simp
  rw [hnn]; rfl

/-- The model's scaled significand `M·2^k` as `(M·2^ρ·2^104)·8^t`, when `k = 104 + ρ + 3t`. -/
theorem cbrt64_scale (M ρ t k : Nat) (hk : k = 104 + ρ + 3 * t) :
    M * 2 ^ k = (M * 2 ^ ρ * 2 ^ 104) * 8 ^ t := by
  rw [show (8 : Nat) ^ t = 2 ^ (3 * t) by rw [Nat.pow_mul], Nat.mul_assoc, Nat.mul_assoc,
    ← Nat.pow_add, ← Nat.pow_add, hk]
  congr 2; omega

theorem cbrt64_E_eq (x : BitVec 64) :
    x.toNat >>> 52 &&& 2047 = x.toNat % 2 ^ 63 / 2 ^ 52 := by
  have := x.isLt
  rw [show (2047 : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  simp only [Nat.reducePow] at *
  omega

/-- A normal operand. -/
theorem cbrt64_normal (x : BitVec 64)
    (hn : (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64) :
    Binary64.AgreesQNaN (Binary64.cbrt x) (cbrtTail (cbrtW x) (cbrtQ x) x) := by
  obtain ⟨hE1, hE2⟩ := cbrt64_E x hn
  obtain ⟨hw1, hw2⟩ := cbrt64_normal_range x hn
  have hw := cbrt64_W_eq x hn
  have hq := cbrt64_q_eq x hn
  have hEq := cbrt64_E_eq x
  have hm : x.toNat % 2 ^ 52 = x.toNat % 2 ^ 63 % 2 ^ 52 := by
    rw [Nat.mod_mod_of_dvd _ (by decide)]
  have hd := decode64_normal x (by simp only [Nat.reducePow] at *; omega)
    (by simp only [Nat.reducePow] at *; omega)
  rw [hEq] at hE1 hE2 hw hq
  rw [hm] at hw
  generalize x.toNat % 2 ^ 63 / 2 ^ 52 = E at hE1 hE2 hw hq hd
  generalize x.toNat % 2 ^ 63 % 2 ^ 52 = f at hw hd
  generalize hkd : cbrtExtra + ((((E : Nat) : Int) - 1075 - cbrtExtra) % 3).toNat = k
  have hk : k = 104 + E % 3 + 3 * ((k - 104 - E % 3) / 3) := by
    rw [← hkd]; unfold cbrtExtra; omega
  have hk1 : 1 ≤ (k - 104 - E % 3) / 3 := by rw [← hkd]; unfold cbrtExtra; omega
  apply cbrt64_finite x _ _ hd hw1 hw2 (by rw [hq]; omega) hk1
  · rw [hkd, hw]; exact cbrt64_scale _ _ _ _ hk
  · rw [hkd, hq]; rw [← hkd] at hk ⊢; unfold cbrtExtra at hk ⊢; omega

/-- The subnormal normalization: `m·2^(1 + 3j)` in `[2^52, 2^55)` and `681 - j`. -/
theorem cbrtNorm_spec (m : BitVec 64) (h1 : 1 ≤ m.toNat) (h2 : m.toNat < 4503599627370496) :
    ∃ j, j ≤ 17 ∧ (cbrtNorm m).1.toNat = m.toNat * 2 ^ (1 + 3 * j) ∧
      (cbrtNorm m).2.toNat = 681 - j ∧ 4503599627370496 ≤ (cbrtNorm m).1.toNat ∧
      (cbrtNorm m).1.toNat < 36028797018963968 := by
  unfold cbrtNorm cbrtNorm5
  dsimp only
  split
  · split
    all_goals simp only [BitVec.le_def, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod] at *
    · exact ⟨17, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨16, by omega, by omega, by omega, by omega, by omega⟩
  · split <;> split <;> split <;> split
    all_goals simp only [BitVec.le_def, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.reducePow, Nat.reduceMod] at *
    all_goals first
      | exact ⟨0, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨1, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨2, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨3, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨5, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨6, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨7, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨8, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨9, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨10, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨11, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨12, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨13, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨14, by omega, by omega, by omega, by omega, by omega⟩
      | exact ⟨15, by omega, by omega, by omega, by omega, by omega⟩

theorem cbrt64_scale_sub (M j : Nat) (hj : j ≤ 17) :
    M * 2 ^ 165 = (M * 2 ^ (1 + 3 * j) * 2 ^ 104) * 8 ^ (20 - j) := by
  rw [show (8 : Nat) ^ (20 - j) = 2 ^ (3 * (20 - j)) by rw [Nat.pow_mul], Nat.mul_assoc,
    Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
  congr 2; omega

/-- A subnormal operand. -/
theorem cbrt64_subnormal (x : BitVec 64) (hm0 : x &&& 4503599627370495#64 ≠ 0#64)
    (hE0 : x >>> 52 &&& 2047#64 = 0#64) :
    Binary64.AgreesQNaN (Binary64.cbrt x)
      (cbrtTail (cbrtNorm (x &&& 4503599627370495#64)).1 (cbrtNorm (x &&& 4503599627370495#64)).2 x) := by
  have hmN : (x &&& 4503599627370495#64).toNat = x.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and]; exact cbrt64_mask52 _
  have hE : x.toNat % 2 ^ 63 / 2 ^ 52 = 0 := by
    have := congrArg BitVec.toNat hE0
    rw [cbrt64_E_toNat, cbrt64_E_eq] at this
    simpa using this
  have hm1 : 1 ≤ x.toNat % 2 ^ 52 := by
    have : (x &&& 4503599627370495#64).toNat ≠ 0 := fun h => hm0 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  have hm63 : x.toNat % 2 ^ 63 = x.toNat % 2 ^ 52 := by
    have : x.toNat % 2 ^ 63 % 2 ^ 52 = x.toNat % 2 ^ 52 := Nat.mod_mod_of_dvd _ (by decide)
    have := Nat.div_add_mod (x.toNat % 2 ^ 63) (2 ^ 52)
    rw [hE] at this; omega
  obtain ⟨j, hj, hw, hq, hw1, hw2⟩ :=
    cbrtNorm_spec (x &&& 4503599627370495#64) (by omega) (by rw [hmN]; exact Nat.mod_lt _ (by decide))
  rw [hmN] at hw
  have hd := decode64_sub x (by omega) (by rw [hm63]; exact Nat.mod_lt _ (by decide))
  rw [hm63] at hd
  have hk : cbrtExtra + (((-1074 : Int) - cbrtExtra) % 3).toNat = 165 := by decide
  apply cbrt64_finite x _ _ hd hw1 hw2 (by rw [hq]; omega) (t := 20 - j) (by omega)
  · rw [hk, hw]; exact cbrt64_scale_sub _ _ hj
  · rw [hk, hq]; omega

/-- Setting the quiet bit of an `f64` NaN gives a quiet NaN. -/
theorem cbrt64_quiet_or (A : Nat) (h : 0x7ff0000000000000 < A % 2 ^ 63) :
    0x7ff8000000000000 ≤ (A ||| 0x8000000000000) % 2 ^ 63 := by
  rw [Nat.or_mod_two_pow]
  simp only [Nat.reducePow, Nat.reduceMod]
  generalize hBd : A % 9223372036854775808 = B at *
  have hB : B < 2 ^ 63 := by rw [← hBd]; exact Nat.mod_lt _ (by decide)
  have hd : (B ||| 2251799813685248) / 2251799813685248 = B / 2251799813685248 ||| 1 := by
    rw [show (2251799813685248 : Nat) = 2 ^ 51 by decide, Nat.or_div_two_pow]
  have hq : B / 2251799813685248 ||| 1 = 4095 := by
    rcases (show B / 2251799813685248 = 4094 ∨ B / 2251799813685248 = 4095 by omega) with e | e <;>
      rw [e] <;> decide
  rw [hq] at hd
  have := Nat.div_mul_le_self (B ||| 2251799813685248) 2251799813685248
  omega

/-- The special operands: `±0` and `±∞` unchanged, a NaN quieted. -/
theorem cbrt64_special (x : BitVec 64)
    (hn : ¬ (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64)
    (hs : ¬ (x &&& 4503599627370495#64 ≠ 0#64 ∧ x >>> 52 &&& 2047#64 = 0#64)) :
    Binary64.AgreesQNaN (Binary64.cbrt x)
      (if x &&& 4503599627370495#64 = 0#64 then x else x ||| 0x8000000000000#64) := by
  have hmN : (x &&& 4503599627370495#64).toNat = x.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and]; exact cbrt64_mask52 _
  have hEN := cbrt64_E_toNat x
  rw [cbrt64_E_eq] at hEN
  have hcls : x.toNat % 2 ^ 63 / 2 ^ 52 = 0 ∨ x.toNat % 2 ^ 63 / 2 ^ 52 = 2047 := by
    rw [BitVec.lt_def, BitVec.toNat_add, hEN] at hn
    simp only [BitVec.toNat_ofNat] at hn
    have : x.toNat % 2 ^ 63 / 2 ^ 52 < 2048 := by
      have := Nat.mod_lt x.toNat (show 0 < 2 ^ 63 by decide); simp only [Nat.reducePow] at *; omega
    omega
  have hm63 : x.toNat % 2 ^ 63 % 2 ^ 52 = x.toNat % 2 ^ 52 := Nat.mod_mod_of_dvd _ (by decide)
  have hsplit := Nat.div_add_mod (x.toNat % 2 ^ 63) (2 ^ 52)
  rw [hm63] at hsplit
  unfold Binary64.AgreesQNaN
  by_cases hm0 : x &&& 4503599627370495#64 = 0#64
  · have hm0' : x.toNat % 2 ^ 52 = 0 := by rw [← hmN, hm0]; rfl
    rw [ite_eq_left hm0]
    have hc : Binary64.cbrt x = x := by
      unfold Binary64.cbrt
      rcases hcls with h0 | h2047
      · rw [decode64_zero x (by omega)]
        apply BitVec.eq_of_toNat_eq
        unfold Binary64.zeroBits Binary64.signBit Binary64.sign
        have := x.isLt
        by_cases hsg : 2 ^ 63 ≤ x.toNat <;> simp [hsg] <;> omega
      · rw [decode64_inf x (by omega)]
        apply BitVec.eq_of_toNat_eq
        unfold Binary64.infBits Binary64.signBit Binary64.sign
        have := x.isLt
        by_cases hsg : 2 ^ 63 ≤ x.toNat <;> simp [hsg] <;> omega
    have hnn : Binary64.isNaN x = false :=
      Bool.eq_false_iff.2 (fun h => by rw [isNaN_iff_bits] at h; omega)
    rw [hc, hnn]; rfl
  · have hm0' : x.toNat % 2 ^ 52 ≠ 0 := by
      intro h0; apply hm0; apply BitVec.eq_of_toNat_eq; rw [hmN, h0]; rfl
    have hE : x.toNat % 2 ^ 63 / 2 ^ 52 = 2047 := by
      rcases hcls with h0 | h2047
      · exfalso; apply hs; refine ⟨hm0, ?_⟩
        apply BitVec.eq_of_toNat_eq; rw [cbrt64_E_toNat, cbrt64_E_eq, h0]; rfl
      · exact h2047
    rw [ite_eq_right hm0]
    have hc : Binary64.cbrt x = Binary64.nanBits := by
      unfold Binary64.cbrt; rw [decode64_nan x (by omega)]
    have hnan : Binary64.isNaN Binary64.nanBits = true := by decide
    rw [hc, hnan]
    unfold Binary64.isQuietNaN
    rw [decide_eq_true_iff, BitVec.toNat_or, BitVec.toNat_ofNat]
    exact cbrt64_quiet_or x.toNat (by omega)

/-- Layer 2 of `cbrt`: the transcription's result agrees with `Binary64.cbrt`, any quiet NaN
where it is NaN. -/
theorem cbrtImpl_agrees (x : BitVec 64) :
    Binary64.AgreesQNaN (Binary64.cbrt x) (cbrtImpl x) := by
  unfold cbrtImpl
  by_cases hn : (x >>> 52 &&& 2047#64) + 0xffffffffffffffff#64 < 0x7fe#64
  · rw [ite_eq_left hn]; exact cbrt64_normal x hn
  · rw [ite_eq_right hn]
    by_cases hs : x &&& 4503599627370495#64 ≠ 0#64 ∧ x >>> 52 &&& 2047#64 = 0#64
    · rw [ite_eq_left hs]; exact cbrt64_subnormal x hs.1 hs.2
    · rw [ite_eq_right hs]; exact cbrt64_special x hn hs

end Builtins.Float
