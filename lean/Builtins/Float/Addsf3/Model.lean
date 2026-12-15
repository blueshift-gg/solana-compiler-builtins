import Builtins.Float.Addsf3.Round

/-!
# `__addsf3`, layer 2: the model's addition, case by case (proved)

Facts about `Ieee754.Binary32.add` that the proof of `__addsf3` reads off (nothing here
mentions bytecode). A binary32 pattern `p` is taken apart as its sign and its magnitude
`|p| = p mod 2^31`:

* `addsf_decode_*`: `decode p` by the magnitude: `0` is a zero, below `2^24` the finite
  `|p|·2^-149` (subnormal, or exponent field 1: either way the pattern is the significand
  at the smallest exponent), up to `inf` the finite `(2^23 + f)·2^(E - 150)`, `inf` an
  infinity, above it a NaN.
* `addsf_add_comm`: the model's sum is commutative (also on special operands).
* `addsf_add_finite`: two finite operands, the second of magnitude at most the first's: the
  exact sum or difference of their significands at the smaller exponent, `+0` if it is
  zero, else rounded under the first operand's sign.
-/

namespace Builtins.Float.Addsf3

open Ieee754
open Ieee754.Binary64 (Value signed)

/-! ## Decoding by the magnitude -/

theorem addsf_biasedExp (p : Binary32.Bits) :
    Binary32.biasedExp p = p.toNat % 2 ^ 31 / 2 ^ 23 := by
  unfold Binary32.biasedExp
  have := p.isLt
  simp only [Nat.reducePow] at *
  omega

theorem addsf_fraction (p : Binary32.Bits) :
    Binary32.fraction p = p.toNat % 2 ^ 31 % 2 ^ 23 := by
  unfold Binary32.fraction
  rw [Nat.mod_mod_of_dvd _ (by decide)]

theorem addsf_decode_zero {p : Binary32.Bits} (h : p.toNat % 2 ^ 31 = 0) :
    Binary32.decode p = .zero (Binary32.sign p) := by
  unfold Binary32.decode
  simp only [addsf_biasedExp, addsf_fraction, h]
  rfl

/-- Below `2^24` (exponent field 0 or 1), a nonzero pattern is its magnitude times
`2^-149`. -/
theorem addsf_decode_lin {p : Binary32.Bits} (h0 : p.toNat % 2 ^ 31 ≠ 0)
    (h : p.toNat % 2 ^ 31 < 2 ^ 24) :
    Binary32.decode p = .finite (Binary32.sign p) (p.toNat % 2 ^ 31) (-149) := by
  unfold Binary32.decode
  simp only [addsf_biasedExp, addsf_fraction]
  generalize p.toNat % 2 ^ 31 = a at h0 h
  simp only [Nat.reducePow] at *
  by_cases h1 : a < 8388608
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      Nat.mod_eq_of_lt h1]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1 <;> omega

/-- From `2^24` to below `inf`: the normal `(2^23 + f)·2^(E - 150)`. -/
theorem addsf_decode_norm {p : Binary32.Bits} (h1 : 2 ^ 24 ≤ p.toNat % 2 ^ 31)
    (h2 : p.toNat % 2 ^ 31 < 0x7f800000) :
    Binary32.decode p = .finite (Binary32.sign p) (2 ^ 23 + p.toNat % 2 ^ 31 % 2 ^ 23)
      ((p.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 150) := by
  unfold Binary32.decode
  simp only [addsf_biasedExp, addsf_fraction]
  generalize p.toNat % 2 ^ 31 = a at h1 h2
  simp only [Nat.reducePow] at *
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem addsf_decode_inf {p : Binary32.Bits} (h : p.toNat % 2 ^ 31 = 0x7f800000) :
    Binary32.decode p = .inf (Binary32.sign p) := by
  unfold Binary32.decode
  simp only [addsf_biasedExp, addsf_fraction, h]
  rfl

theorem addsf_decode_nan {p : Binary32.Bits} (h : 0x7f800000 < p.toNat % 2 ^ 31) :
    Binary32.decode p = .nan := by
  unfold Binary32.decode
  simp only [addsf_biasedExp, addsf_fraction]
  have hb : p.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  generalize p.toNat % 2 ^ 31 = a at h hb
  simp only [Nat.reducePow] at *
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

/-! ## Commutativity -/

theorem addsf_add_comm (a b : Binary32.Bits) : Binary32.add a b = Binary32.add b a := by
  unfold Binary32.add
  generalize Binary32.decode a = da
  generalize Binary32.decode b = db
  cases da with
  | nan => cases db <;> rfl
  | inf s =>
    cases db with
    | nan => rfl
    | inf t =>
      show (if s = t then Binary32.infBits s else Binary32.nanBits) =
        (if t = s then Binary32.infBits t else Binary32.nanBits)
      by_cases h : s = t
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    | zero t => rfl
    | finite t n f => rfl
  | zero s =>
    cases db with
    | nan => rfl
    | inf t => rfl
    | zero t => show Binary32.zeroBits (s && t) = Binary32.zeroBits (t && s); rw [Bool.and_comm]
    | finite t n f => rfl
  | finite s m e =>
    cases db with
    | nan => rfl
    | inf t => rfl
    | zero t => rfl
    | finite t n f =>
      simp only
      rw [Int.min_comm e f, Int.add_comm]

/-! ## Two finite operands -/

theorem addsf_zeroBits_false : Binary32.zeroBits false = 0 := by
  unfold Binary32.zeroBits Binary32.signBit; simp

/-- The model's rounding of a signed integer `(-1)^s·N`. -/
theorem addsf_round_signed (s : Bool) (N : Nat) (e : Int) :
    (if signed s N = 0 then Binary32.zeroBits false
      else Binary32.roundExact (decide (signed s N < 0)) (signed s N).natAbs e) =
      if N = 0 then 0 else Binary32.roundExact s N e := by
  by_cases hN : N = 0
  · subst hN
    rw [ite_eq_left (by cases s <;> simp [signed]), ite_eq_left rfl, addsf_zeroBits_false]
  · rw [ite_eq_right (by cases s <;> simp [signed] <;> omega), ite_eq_right hN]
    cases s
    · simp only [signed, Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
      rw [decide_eq_false (by omega)]
    · simp only [signed, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
      rw [decide_eq_true (by omega)]

/-- The model's sum of two finite operands, `|b| ≤ |a|` as exact values at the common
exponent (`Q ≤ P`): `+0` for a zero sum, else rounded under `a`'s sign. -/
theorem addsf_add_finite {a b : Binary32.Bits} {sa sb : Bool} {ma mb : Nat} {ea eb : Int}
    (hda : Binary32.decode a = .finite sa ma ea) (hdb : Binary32.decode b = .finite sb mb eb)
    (P Q : Nat) (hP : ma * 2 ^ (ea - min ea eb).toNat = P)
    (hQ : mb * 2 ^ (eb - min ea eb).toNat = Q) (hle : Q ≤ P) :
    Binary32.add a b =
      if (if sa = sb then P + Q else P - Q) = 0 then 0
      else Binary32.roundExact sa (if sa = sb then P + Q else P - Q) (min ea eb) := by
  unfold Binary32.add
  rw [hda, hdb]
  simp only
  rw [hP, hQ]
  generalize min ea eb = e
  have hz : signed sa P + signed sb Q = signed sa (if sa = sb then P + Q else P - Q) := by
    cases sa <;> cases sb <;> simp [signed] <;> omega
  rw [hz, addsf_round_signed]

end Builtins.Float.Addsf3
