import Builtins.Float.Sqrt.Fin
import Builtins.Float.Sqrt.Norm
import Builtins.Float.Sqrt.Model
import Builtins.Float.Truncdfsf2Math
import Builtins.Float.RoundIntMath
import Builtins.Float.MinMax

/-!
# `sqrt`: the transcription agrees with the model (proved)

`sqrtImpl_agrees`: `AgreesQNaN (Binary64.sqrt x) (sqrtImpl x)` for every bit pattern `x`.

* A positive normal `x` (`sqrt_normal`): the significand `m`, doubled when the unbiased
  exponent is odd, is `H ∈ [2^52, 2^54)`; `sqrtFin_spec` gives the packing of the integer
  `F` nearest `√(H·2^52)` under the exponent field `(e - 1)/2 + 511` (`e` biased), and the
  model's scaled significand `m·2^(110 + [e even])` is `H·2^52·4^29`, so
  `sqrt_finite_eq` packs the same `F` under the same exponent field.
* A positive subnormal `x` (`sqrt_subnormal`): `sqrtNorm_spec` shifts it by an even
  `k ≤ 52` into `[2^52, 2^54)`; the model's `x·2^110` is `H·2^52·4^(29 - k/2)`, and the
  bytecode's exponent field `(-k)/2 + 511` (in 12 bits) is the model's `511 - k/2`.
* The special operands (`sqrt_special`): `±0` and `+∞` come back unchanged, a NaN quieted
  and any other negative operand as the quiet NaN, where the model gives `±0`, `+∞` and
  NaN.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The nearest integer to `√N` for `N < 2^106` is at most `2^53`. -/
theorem sqrt_F_le {N F G : Nat} (hG : G + 1 = 2 * F) (h1 : G * G < 4 * N) (hN : N < 2 ^ 106) :
    F ≤ 2 ^ 53 := by
  have : G < 2 ^ 54 := by
    apply Nat.lt_of_not_le; intro h
    have := Nat.mul_self_le_mul_self h
    omega
  omega

/-- The nearest integer to `√N` for `N ≥ 2^104` is at least `2^52`. -/
theorem sqrt_F_ge {N F G : Nat} (hG : G + 1 = 2 * F) (h2 : 4 * N < (G + 2) * (G + 2))
    (hN : 2 ^ 104 ≤ N) : 2 ^ 52 ≤ F := by
  have : 2 ^ 53 ≤ G + 2 := by
    apply Nat.le_of_not_lt; intro h
    have := Nat.mul_self_le_mul_self (show G + 2 ≤ 2 ^ 53 - 1 by omega)
    omega
  omega

/-- The packed result is not a NaN. -/
theorem sqrt_pack_not_nan {B F : Nat} (hB : B ≤ 1022) (hF : F ≤ 2 ^ 53) :
    isNaN (BitVec.ofNat 64 (B * 2 ^ 52 + 511 * 2 ^ 52 + F)) = false := by
  apply isNaN_of_le
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sqrt_normal (x : BitVec 64) (hn : x >>> 52 + 0xffffffffffffffff#64 < 0x7fe#64) :
    AgreesQNaN (sqrt x) (sqrtImpl x) := by
  have hx := x.isLt
  have hbe : (x >>> 52).toNat = x.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hn' : (x.toNat / 2 ^ 52 + 18446744073709551615) % 2 ^ 64 < 2046 := by
    rw [BitVec.lt_def, BitVec.toNat_add, hbe] at hn; simpa using hn
  have he1 : (x >>> 52 + 0xffffffffffffffff#64).toNat = x.toNat / 2 ^ 52 - 1 := by
    rw [BitVec.toNat_add, hbe]; simp only [BitVec.toNat_ofNat]; omega
  have hb1 : 1 ≤ x.toNat / 2 ^ 52 ∧ x.toNat / 2 ^ 52 ≤ 2046 := by omega
  unfold sqrtImpl
  rw [ite_eq_left hn]
  generalize he1d : x >>> 52 + 0xffffffffffffffff#64 = e1 at he1
  -- the significand `m` and `H = m·2^par`
  have hm : (x - e1 <<< 52).toNat = 2 ^ 52 + x.toNat % 2 ^ 52 := by
    have hs : (e1 <<< 52).toNat = (x.toNat / 2 ^ 52 - 1) * 2 ^ 52 := by
      rw [BitVec.toNat_shiftLeft, he1, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs]; omega), hs]
    omega
  have hpar : e1.toNat % 2 % 64 = e1.toNat % 2 := by omega
  have hH : ((x - e1 <<< 52) <<< (e1.toNat % 2 % 64)).toNat =
      (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (e1.toNat % 2) := by
    rw [hpar, BitVec.toNat_shiftLeft, hm, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    have : 2 ^ (e1.toNat % 2) ≤ 2 := by
      rcases Nat.mod_two_eq_zero_or_one e1.toNat with h | h <;> rw [h] <;> decide
    have := Nat.mul_le_mul_left (2 ^ 52 + x.toNat % 2 ^ 52) this
    omega
  have hH1 : 2 ^ 52 ≤ ((x - e1 <<< 52) <<< (e1.toNat % 2 % 64)).toNat := by
    rw [hH]; have := Nat.two_pow_pos (e1.toNat % 2)
    have := Nat.mul_le_mul_left (2 ^ 52 + x.toNat % 2 ^ 52) this; omega
  have hH2 : ((x - e1 <<< 52) <<< (e1.toNat % 2 % 64)).toNat < 2 ^ 54 := by
    rw [hH]
    have : 2 ^ (e1.toNat % 2) ≤ 2 := by
      rcases Nat.mod_two_eq_zero_or_one e1.toNat with h | h <;> rw [h] <;> decide
    have := Nat.mul_le_mul_left (2 ^ 52 + x.toNat % 2 ^ 52) this
    omega
  obtain ⟨F, G, hG, g1, g2, hres⟩ := sqrtFin_spec _ e1 hH1 hH2
  have hF1 := sqrt_F_le hG g1 (by omega)
  -- `sqrtTail` is `sqrtFin` on the shifted significand
  have htail : sqrtTail (x - e1 <<< 52) e1 =
      BitVec.ofNat 64 (e1.toNat / 2 * 2 ^ 52 + 511 * 2 ^ 52 + F) := hres
  rw [htail]
  -- the model
  have hdec : decode x = .finite false (2 ^ 52 + x.toNat % 2 ^ 52)
      ((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075) := by
    rw [decode_normal x (by omega) (by omega)]
    congr 1
    unfold sign; simp; omega
  rw [show x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 by omega] at hdec
  generalize hm' : 2 ^ 52 + x.toNat % 2 ^ 52 = m at *
  generalize hbd : x.toNat / 2 ^ 52 = be at *
  rw [he1] at hH hres htail ⊢
  -- `k = 110 + par`, `m·2^k = H·2^52·4^29`
  have hk2 : ((if (((be : Nat) : Int) - 1075) % 2 = 0 then sqrtExtra else sqrtExtra + 1) = 110 ∧
      (be - 1) % 2 = 0) ∨
      ((if (((be : Nat) : Int) - 1075) % 2 = 0 then sqrtExtra else sqrtExtra + 1) = 111 ∧
      (be - 1) % 2 = 1) := by
    by_cases h : (((be : Nat) : Int) - 1075) % 2 = 0
    · left; rw [ite_eq_left h]; exact ⟨rfl, by omega⟩
    · right; rw [ite_eq_right h]; exact ⟨rfl, by omega⟩
  have hn : m * 2 ^ (if (((be : Nat) : Int) - 1075) % 2 = 0 then sqrtExtra else sqrtExtra + 1) =
      (m * 2 ^ ((be - 1) % 2) * 2 ^ 52) * 4 ^ 29 := by
    rw [show (4 : Nat) ^ 29 = 2 ^ 58 by decide, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add,
      ← Nat.pow_add]
    congr 2; omega
  generalize hHn : m * 2 ^ ((be - 1) % 2) = Hn at *
  rw [he1] at hH1 hH2 g1 g2
  rw [hH] at hH1 hH2 g1 g2
  rw [sqrt_finite_eq hdec (N := Hn * 2 ^ 52) (t := 29) (F := F) (G := G)
    (by decide) hn (by omega) (by omega) hG g1 g2 (by omega) (by omega)]
  have hB : ((((be : Nat) : Int) - 1075 -
      ((if (((be : Nat) : Int) - 1075) % 2 = 0 then sqrtExtra else sqrtExtra + 1 : Nat) : Int)) / 2 -
      1 + ((53 + 29 : Nat) : Int) + 1022).toNat = (be - 1) / 2 + 511 := by
    omega
  rw [hB, Nat.add_mul]
  exact agreesQ_self (sqrt_pack_not_nan (by omega) (sqrt_F_le hG g1 (by omega)))

theorem sqrt_subnormal (x : BitVec 64) (hx0 : x ≠ 0#64) (hx52 : x >>> 52 = 0#64) :
    AgreesQNaN (sqrt x) (sqrtTail (sqrtNorm x).1 (sqrtNorm x).2) := by
  have hlt : x.toNat < 2 ^ 52 := by
    have := congrArg BitVec.toNat hx52
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this; simp at this; omega
  have hpos : 1 ≤ x.toNat := by
    have : x.toNat ≠ 0 := fun h => hx0 (BitVec.eq_of_toNat_eq (by simp [h]))
    omega
  obtain ⟨k, hk0, _, hHv, hH1, hH2, hE⟩ := sqrtNorm_spec x hpos hlt
  have hk52 : k ≤ 52 := by
    have : 2 ^ k < 2 ^ 54 := by
      have := Nat.mul_le_mul_right (2 ^ k) hpos; omega
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).1 this
    omega
  generalize (sqrtNorm x).1 = h0 at *
  generalize (sqrtNorm x).2 = e1 at *
  subst hE
  have he1 : (0#64 - BitVec.ofNat 64 k).toNat = (2 ^ 64 - k) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hpar : (0#64 - BitVec.ofNat 64 k).toNat % 2 % 64 = 0 := by rw [he1]; omega
  have hsh : h0 <<< ((0#64 - BitVec.ofNat 64 k).toNat % 2 % 64) = h0 := by
    rw [hpar]; exact BitVec.shiftLeft_zero h0
  obtain ⟨F, G, hG, g1, g2, hres⟩ := sqrtFin_spec h0 (0#64 - BitVec.ofNat 64 k) hH1 hH2
  have htail : sqrtTail h0 (0#64 - BitVec.ofNat 64 k) =
      BitVec.ofNat 64 ((0#64 - BitVec.ofNat 64 k).toNat / 2 * 2 ^ 52 + 511 * 2 ^ 52 + F) := by
    unfold sqrtTail; rw [hsh]; exact hres
  rw [htail]
  -- the model
  have hdec : decode x = .finite false x.toNat (-1074) := by
    rw [decode64_sub x (by omega) (by omega)]
    congr 1
    · unfold sign; simp; omega
    · omega
  have hk : (if ((-1074 : Int)) % 2 = 0 then sqrtExtra else sqrtExtra + 1) = 110 := by decide
  have hn : x.toNat * 2 ^ (if ((-1074 : Int)) % 2 = 0 then sqrtExtra else sqrtExtra + 1) =
      (h0.toNat * 2 ^ 52) * 4 ^ (29 - k / 2) := by
    rw [hk, hHv, show (4 : Nat) ^ (29 - k / 2) = 2 ^ (58 - k) by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; omega,
      Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega
  rw [sqrt_finite_eq hdec (N := h0.toNat * 2 ^ 52) (t := 29 - k / 2) (F := F) (G := G)
    (by omega) hn (by omega) (by omega) hG g1 g2 (by rw [hk]; omega)
    (by rw [hk]; have := sqrt_F_le hG g1 (by omega); omega)]
  have hB : ((-1074 - ((if ((-1074 : Int)) % 2 = 0 then sqrtExtra else sqrtExtra + 1 : Nat) : Int)) /
      2 - 1 + ((53 + (29 - k / 2) : Nat) : Int) + 1022).toNat = 511 - k / 2 := by
    rw [hk]; omega
  rw [hB, he1]
  have hF1 := sqrt_F_le hG g1 (by omega)
  have heq : BitVec.ofNat 64 ((2 ^ 64 - k) % 2 ^ 64 / 2 * 2 ^ 52 + 511 * 2 ^ 52 + F) =
      BitVec.ofNat 64 ((511 - k / 2) * 2 ^ 52 + F) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, Nat.reducePow]
    omega
  rw [heq]
  apply agreesQ_self
  apply isNaN_of_le
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Setting the quiet bit of a NaN gives a quiet NaN. -/
theorem sqrt_quiet_or (x : BitVec 64) (h : 0x7ff0000000000000 < x.toNat % 2 ^ 63) :
    isQuietNaN (x ||| 0x8000000000000#64) = true := by
  unfold isQuietNaN
  rw [decide_eq_true_iff, BitVec.toNat_or, Nat.or_mod_two_pow]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  generalize hAd : x.toNat % 9223372036854775808 = A at *
  have hA : A < 2 ^ 63 := by rw [← hAd]; exact Nat.mod_lt _ (by decide)
  have hd : (A ||| 2251799813685248) / 2251799813685248 = A / 2251799813685248 ||| 1 := by
    rw [show (2251799813685248 : Nat) = 2 ^ 51 by decide, Nat.or_div_two_pow]
  have hq : A / 2251799813685248 ||| 1 = 4095 := by
    rcases (show A / 2251799813685248 = 4094 ∨ A / 2251799813685248 = 4095 by omega) with e | e <;>
      rw [e] <;> decide
  rw [hq] at hd
  have := Nat.div_mul_le_self (A ||| 2251799813685248) 2251799813685248
  omega

theorem sqrt_special (x : BitVec 64) (hn : ¬ x >>> 52 + 0xffffffffffffffff#64 < 0x7fe#64)
    (hs : ¬ (x ≠ 0#64 ∧ x >>> 52 = 0#64)) :
    AgreesQNaN (sqrt x)
      (if x = 0x7ff0000000000000#64 ∨ x <<< 1 = 0#64 then x
       else if x <<< 1 < 0xffe0000000000001#64 then 0x7ff8000000000000#64
       else x ||| 0x8000000000000#64) := by
  have hx := x.isLt
  have hbe : (x >>> 52).toNat = x.toNat / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  -- `x` is `±0`, or its exponent field is all ones, or it is negative
  have hcls : x.toNat = 0 ∨ 2047 ≤ x.toNat / 2 ^ 52 := by
    rw [BitVec.lt_def, BitVec.toNat_add, hbe] at hn
    simp only [BitVec.toNat_ofNat] at hn
    by_cases h0 : x.toNat / 2 ^ 52 = 0
    · left
      apply Decidable.byContradiction; intro hne
      apply hs; refine ⟨fun e => hne (by rw [e]; rfl), ?_⟩
      apply BitVec.eq_of_toNat_eq; rw [hbe, h0]; rfl
    · right; omega
  have hshl : (x <<< 1).toNat = x.toNat % 2 ^ 63 * 2 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  unfold AgreesQNaN
  by_cases habs0 : x.toNat % 2 ^ 63 = 0
  · -- `±0`
    have hz : x <<< 1 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hshl, habs0]; rfl)
    rw [ite_eq_left (Or.inr hz)]
    have hd := decode64_zero x habs0
    have : sqrt x = x := by
      unfold sqrt; rw [hd]; unfold zeroBits signBit sign
      apply BitVec.eq_of_toNat_eq
      by_cases h63 : 2 ^ 63 ≤ x.toNat
      · simp [h63]; omega
      · simp [h63]; omega
    rw [this, isNaN_of_le x (by omega)]; rfl
  · by_cases hnan : 0x7ff0000000000000 < x.toNat % 2 ^ 63
    · -- NaN: quieted
      have hd := decode64_nan x hnan
      have hsq : sqrt x = nanBits := by unfold sqrt; rw [hd]
      rw [hsq, show isNaN nanBits = true by decide, ite_eq_left rfl]
      have h1 : ¬ (x = 0x7ff0000000000000#64 ∨ x <<< 1 = 0#64) := by
        rintro (e | e)
        · rw [e] at hnan; simp at hnan
        · have := congrArg BitVec.toNat e; rw [hshl] at this; simp at this; omega
      have h2 : ¬ x <<< 1 < 0xffe0000000000001#64 := by
        rw [BitVec.lt_def, hshl]; simp only [BitVec.toNat_ofNat]; omega
      rw [ite_eq_right h1, ite_eq_right h2]
      exact sqrt_quiet_or x hnan
    · -- `±∞` or negative: `x` is `+∞`, or the result is the quiet NaN
      have hneg : x.toNat = 0x7ff0000000000000 ∨ 2 ^ 63 ≤ x.toNat := by omega
      rcases hneg with hinf | hneg
      · have hx' : x = 0x7ff0000000000000#64 := BitVec.eq_of_toNat_eq (by rw [hinf]; rfl)
        rw [ite_eq_left (Or.inl hx')]
        have hd := decode64_inf x (by omega)
        have hsx : sign x = false := by unfold sign; simp; omega
        have : sqrt x = x := by unfold sqrt; rw [hd, hsx]; simp [hx']; decide
        have hnn : isNaN x = false :=
          Bool.eq_false_iff.2 (fun h => by rw [isNaN_iff_bits] at h; omega)
        rw [this, hnn]; rfl
      · have hsx : sign x = true := by unfold sign; simp; omega
        have hsq : sqrt x = nanBits := by
          unfold sqrt
          by_cases hi : x.toNat % 2 ^ 63 = 0x7ff0000000000000
          · rw [decode64_inf x hi, hsx]; rfl
          · by_cases hsub : x.toNat % 2 ^ 63 < 2 ^ 52
            · rw [decode64_sub x (by omega) hsub, hsx]; rfl
            · rw [decode64_normal x (by omega) (by omega), hsx]; rfl
        rw [hsq, show isNaN nanBits = true by decide, ite_eq_left rfl]
        have h1 : ¬ (x = 0x7ff0000000000000#64 ∨ x <<< 1 = 0#64) := by
          rintro (e | e)
          · rw [e] at hneg; simp at hneg
          · have := congrArg BitVec.toNat e; rw [hshl] at this; simp at this; omega
        have h2 : x <<< 1 < 0xffe0000000000001#64 := by
          rw [BitVec.lt_def, hshl]; simp only [BitVec.toNat_ofNat]; omega
        rw [ite_eq_right h1, ite_eq_left h2]
        decide

/-- Layer 2 of `sqrt`: the transcription agrees with `Binary64.sqrt`, any quiet NaN where it
is NaN. -/
theorem sqrtImpl_agrees (x : BitVec 64) : AgreesQNaN (sqrt x) (sqrtImpl x) := by
  by_cases hn : x >>> 52 + 0xffffffffffffffff#64 < 0x7fe#64
  · exact sqrt_normal x hn
  · unfold sqrtImpl
    rw [ite_eq_right hn]
    by_cases hs : x ≠ 0#64 ∧ x >>> 52 = 0#64
    · rw [ite_eq_left hs]; exact sqrt_subnormal x hs.1 hs.2
    · rw [ite_eq_right hs]; exact sqrt_special x hn hs

end Builtins.Float
