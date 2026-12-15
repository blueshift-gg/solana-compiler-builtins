import Ieee754.Binary64

/-!
# The f64 ordered comparison of `__gedf2` / `__gtdf2`, and its meaning

`__gedf2` and `__gtdf2` compile to the same bytecode: Rust's `cmp_f64_gt_ge`
(`src/float/cmp.rs`). `cmpGtGe` transcribes it in `BitVec 64` (the `if` conditions are
the ones the bytecode tests). This module proves, with no reference to the bytecode,
what it computes in terms of the reference model (`Ieee754.Binary64`):

* `cmpGtGe_range`: the result is `-1`, `0` or `1`;
* `cmpGtGe_ge`: it is `≥ 0` (as a signed integer) iff `ge a b`;
* `cmpGtGe_gt`: it is `> 0` iff `gt a b`.

The core is `cmpGtGe_eq_cmp3`: on non-NaN operands the result is the three-way
comparison of `key a` and `key b`, where `key x = scaled (decode x)` (`scaled_decode`)
is the sign applied to `magScaled` of the bits below the sign bit, and `magScaled` is
strictly increasing on `0 .. 0x7ff0000000000000` (`magScaled_lt`): within a binade it
grows with the fraction, a binade's values are below `2^(E+52) ≤` the next binade's
smallest, and every finite value is below `2^2098 < 2^2100`, the image of infinity.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The bytecode's algorithm, as written in `src/float/cmp.rs` (`cmp_f64_gt_ge`): `-1`
if either operand is NaN; `0` for `±0` against `±0`; otherwise the signed comparison
of the bit patterns, reversed when both are negative. -/
def cmpGtGe (a b : BitVec 64) : BitVec 64 :=
  if 0x7ff0000000000000#64 < a &&& 0x7fffffffffffffff#64 then -1
  else if 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64 then -1
  else if (b &&& 0x7fffffffffffffff#64) ||| (a &&& 0x7fffffffffffffff#64) = 0 then 0
  else if (-1#64).slt (b &&& a) then
    (if a.slt b then -1 else if a = b then 0 else 1)
  else (if b.slt a then -1 else if a = b then 0 else 1)

/-! ## The magnitude of a non-NaN value -/

/-- `scaled` of the nonnegative value whose bits (sign bit clear) are `n`:
`f` for a subnormal or zero, `(2^52 + f) · 2^(E-1)` for a normal, `2^2100` for `+∞`. -/
def magScaled (n : Nat) : Nat :=
  if n / 2 ^ 52 = 2047 then 2 ^ 2100
  else if n / 2 ^ 52 = 0 then n % 2 ^ 52
  else (2 ^ 52 + n % 2 ^ 52) * 2 ^ (n / 2 ^ 52 - 1)

/-- A finite value of biased exponent `E` is below `2^(E+52)`. -/
theorem magScaled_lt_pow (n : Nat) (h : n / 2 ^ 52 ≤ 2046) :
    magScaled n < 2 ^ (n / 2 ^ 52 + 52) := by
  unfold magScaled
  rw [ite_eq_right (by omega)]
  split
  · next h0 => rw [h0]; exact Nat.mod_lt _ (by decide)
  · next h0 =>
    have : 2 ^ (n / 2 ^ 52 + 52) = 2 ^ 53 * 2 ^ (n / 2 ^ 52 - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right (by have := Nat.mod_lt n (show 2 ^ 52 > 0 by decide); omega)
      (Nat.two_pow_pos _)

/-- A normal value of biased exponent `E` is at least `2^(E+51)`. -/
theorem pow_le_magScaled (n : Nat) (h1 : 1 ≤ n / 2 ^ 52) (h : n / 2 ^ 52 ≤ 2046) :
    2 ^ (n / 2 ^ 52 + 51) ≤ magScaled n := by
  unfold magScaled
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have : 2 ^ (n / 2 ^ 52 + 51) = 2 ^ 52 * 2 ^ (n / 2 ^ 52 - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [this]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

/-- `magScaled` is strictly increasing on the non-NaN patterns. -/
theorem magScaled_lt {n m : Nat} (hnm : n < m) (hm : m ≤ 0x7ff0000000000000) :
    magScaled n < magScaled m := by
  have hEn : n / 2 ^ 52 ≤ 2046 := by omega
  have hEle : n / 2 ^ 52 ≤ m / 2 ^ 52 := Nat.div_le_div_right (Nat.le_of_lt hnm)
  by_cases hF : m / 2 ^ 52 = 2047
  · -- `m` is `+∞`.
    have h1 := magScaled_lt_pow n hEn
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (show n / 2 ^ 52 + 52 ≤ 2098 by omega)
    have h3 := Nat.pow_lt_pow_right (a := 2) (by decide) (show 2098 < 2100 by decide)
    have : magScaled m = 2 ^ 2100 := by unfold magScaled; rw [ite_eq_left hF]
    omega
  have hFm : m / 2 ^ 52 ≤ 2046 := by omega
  by_cases hlt : n / 2 ^ 52 < m / 2 ^ 52
  · -- Different binades.
    have h1 := magScaled_lt_pow n hEn
    have h2 : 2 ^ (n / 2 ^ 52 + 52) ≤ 2 ^ (m / 2 ^ 52 + 51) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := pow_le_magScaled m (by omega) hFm
    omega
  · -- The same binade: the fractions decide.
    have hE : n / 2 ^ 52 = m / 2 ^ 52 := by omega
    have hf : n % 2 ^ 52 < m % 2 ^ 52 := by omega
    unfold magScaled
    rw [ite_eq_right (by omega), ite_eq_right hF, hE]
    split
    · exact hf
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

theorem magScaled_zero : magScaled 0 = 0 := by
  unfold magScaled; simp

/-! ## `scaled ∘ decode` on the bits -/

theorem signed_zero (s : Bool) : signed s 0 = 0 := by cases s <;> rfl

/-- The NaN patterns: the bits below the sign bit exceed `0x7ff0000000000000`. -/
theorem scaled_decode_nan (x : Bits) (h : 0x7ff0000000000000 < x.toNat % 2 ^ 63) :
    scaled (decode x) = none := by
  have hx := x.isLt
  unfold decode biasedExp fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rfl

/-- A non-NaN pattern: its sign applied to `magScaled` of the bits below the sign bit. -/
theorem scaled_decode (x : Bits) (h : x.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) :
    scaled (decode x) = some (signed (sign x) (magScaled (x.toNat % 2 ^ 63))) := by
  have hx := x.isLt
  have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat % 2 ^ 63 / 2 ^ 52 := by omega
  have hf : x.toNat % 2 ^ 52 = x.toNat % 2 ^ 63 % 2 ^ 52 := by omega
  unfold decode biasedExp fraction magScaled
  simp only [hE, hf]
  generalize x.toNat % 2 ^ 63 = n at h
  by_cases h1 : n / 2 ^ 52 = 2047
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h0 : n / 2 ^ 52 = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      split
      · next hz => rw [hz, signed_zero]; rfl
      · simp [scaled]
    · rw [ite_eq_right h0, ite_eq_right h0]
      have : ((n / 2 ^ 52 : Nat) - 1075 + 1074 : Int).toNat = n / 2 ^ 52 - 1 := by omega
      simp only [scaled, this]

/-! ## The three-way comparison -/

/-- `-1`, `0`, `1` as `x < y`, `x = y`, `x > y`. -/
def cmp3 (x y : Int) : BitVec 64 := if x < y then -1 else if x = y then 0 else 1

/-- The image of a non-NaN pattern under `scaled ∘ decode`. -/
def key (x : Bits) : Int := signed (sign x) (magScaled (x.toNat % 2 ^ 63))

theorem toNat_and_abs (a : BitVec 64) :
    (a &&& 0x7fffffffffffffff#64).toNat = a.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and,
    show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem toInt_cond (a : BitVec 64) :
    a.toInt = if 2 ^ 63 ≤ a.toNat then (a.toNat : Int) - (2 : Int) ^ 64 else a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> split <;> first | rfl | omega

/-- On non-NaN operands, the bytecode's answer is the three-way comparison of the
model's integer images. -/
theorem cmpGtGe_eq_cmp3 (a b : Bits) (ha : a.toNat % 2 ^ 63 ≤ 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) :
    cmpGtGe a b = cmp3 (key a) (key b) := by
  have hA := a.isLt
  have hB := b.isLt
  have hsa : (-1#64).slt (b &&& a) = !(b.msb && a.msb) := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_msb_cond (b &&& a), BitVec.msb_and]
    have ht := (b &&& a).isLt
    generalize (b &&& a).toNat = t at ht ⊢
    cases b.msb <;> cases a.msb <;> simp <;> omega
  have hzero : (b &&& 0x7fffffffffffffff#64) ||| (a &&& 0x7fffffffffffffff#64) = 0 ↔
      a.toNat % 2 ^ 63 = 0 ∧ b.toNat % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_or, toNat_and_abs, toNat_and_abs]
    simp [Nat.or_eq_zero_iff, and_comm]
  -- What the model's side needs about `magScaled`: it is strictly increasing, and zero
  -- only at zero.
  have hord : (a.toNat % 2 ^ 63 < b.toNat % 2 ^ 63 ∧
        magScaled (a.toNat % 2 ^ 63) < magScaled (b.toNat % 2 ^ 63)) ∨
      (a.toNat % 2 ^ 63 = b.toNat % 2 ^ 63 ∧
        magScaled (a.toNat % 2 ^ 63) = magScaled (b.toNat % 2 ^ 63)) ∨
      (b.toNat % 2 ^ 63 < a.toNat % 2 ^ 63 ∧
        magScaled (b.toNat % 2 ^ 63) < magScaled (a.toNat % 2 ^ 63)) := by
    rcases Nat.lt_trichotomy (a.toNat % 2 ^ 63) (b.toNat % 2 ^ 63) with h | h | h
    · exact Or.inl ⟨h, magScaled_lt h hb⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h]⟩)
    · exact Or.inr (Or.inr ⟨h, magScaled_lt h ha⟩)
  have hz : ∀ n, n ≤ 0x7ff0000000000000 →
      (n = 0 ∧ magScaled n = 0) ∨ (0 < n ∧ 0 < magScaled n) := fun n hn => by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl ⟨h, by rw [h, magScaled_zero]⟩
    · have := magScaled_lt h hn
      rw [magScaled_zero] at this
      exact Or.inr ⟨h, this⟩
  have hza := hz _ ha
  have hzb := hz _ hb
  clear hz
  unfold cmpGtGe key cmp3
  rw [ite_eq_right (by rw [BitVec.lt_def, toNat_and_abs]; simp; omega),
    ite_eq_right (by rw [BitVec.lt_def, toNat_and_abs]; simp; omega), hsa,
    BitVec.slt_eq_decide, BitVec.slt_eq_decide, toInt_cond a, toInt_cond b,
    BitVec.msb_eq_decide, BitVec.msb_eq_decide]
  simp only [hzero, ← BitVec.toNat_inj (x := a), sign, signed]
  generalize magScaled (a.toNat % 2 ^ 63) = x at *
  generalize magScaled (b.toNat % 2 ^ 63) = y at *
  by_cases sa : 2 ^ 63 ≤ a.toNat <;> by_cases sb : 2 ^ 63 ≤ b.toNat <;>
    simp only [sa, sb, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, ite_true, ite_false] <;>
    (repeat' split) <;>
    (try simp only [decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true] at *) <;>
    first | rfl | (exfalso; omega)

/-! ## The contract -/

theorem cmpGtGe_range (a b : Bits) :
    cmpGtGe a b = -1 ∨ cmpGtGe a b = 0 ∨ cmpGtGe a b = 1 := by
  unfold cmpGtGe
  repeat' split
  all_goals simp

theorem toInt_cmp3 (x y : Int) :
    (cmp3 x y).toInt = if x < y then -1 else if x = y then 0 else 1 := by
  unfold cmp3; split <;> (try split) <;> rfl

theorem toInt_neg_one : (-1 : BitVec 64).toInt = -1 := rfl

theorem cmpGtGe_nan_left (a b : Bits) (h : 0x7ff0000000000000 < a.toNat % 2 ^ 63) :
    cmpGtGe a b = -1 := by
  unfold cmpGtGe
  rw [ite_eq_left (by rw [BitVec.lt_def, toNat_and_abs]; exact h)]

theorem cmpGtGe_nan_right (a b : Bits) (h : 0x7ff0000000000000 < b.toNat % 2 ^ 63) :
    cmpGtGe a b = -1 := by
  unfold cmpGtGe
  split
  · rfl
  · rw [ite_eq_left (by rw [BitVec.lt_def, toNat_and_abs]; exact h)]

/-- `__gedf2`'s contract: the result is `≥ 0` iff `a ≥ b`. -/
theorem cmpGtGe_ge (a b : Bits) : 0 ≤ (cmpGtGe a b).toInt ↔ ge a b = true := by
  by_cases ha : 0x7ff0000000000000 < a.toNat % 2 ^ 63
  · rw [cmpGtGe_nan_left a b ha]
    simp only [ge, le, scaled_decode_nan a ha, toInt_neg_one]
    cases scaled (decode b) <;> simp
  by_cases hb : 0x7ff0000000000000 < b.toNat % 2 ^ 63
  · rw [cmpGtGe_nan_right a b hb]
    simp only [ge, le, scaled_decode_nan b hb, toInt_neg_one]
    simp
  rw [cmpGtGe_eq_cmp3 a b (by omega) (by omega), toInt_cmp3]
  simp only [ge, le, scaled_decode a (by omega), scaled_decode b (by omega)]
  show _ ↔ decide (key b ≤ key a) = true
  generalize key a = x
  generalize key b = y
  split <;> (try split) <;> simp <;> omega

/-- `__gtdf2`'s contract: the result is `> 0` iff `a > b`. -/
theorem cmpGtGe_gt (a b : Bits) : 0 < (cmpGtGe a b).toInt ↔ gt a b = true := by
  by_cases ha : 0x7ff0000000000000 < a.toNat % 2 ^ 63
  · rw [cmpGtGe_nan_left a b ha]
    simp only [gt, lt, scaled_decode_nan a ha, toInt_neg_one]
    cases scaled (decode b) <;> simp
  by_cases hb : 0x7ff0000000000000 < b.toNat % 2 ^ 63
  · rw [cmpGtGe_nan_right a b hb]
    simp only [gt, lt, scaled_decode_nan b hb, toInt_neg_one]
    simp
  rw [cmpGtGe_eq_cmp3 a b (by omega) (by omega), toInt_cmp3]
  simp only [gt, lt, scaled_decode a (by omega), scaled_decode b (by omega)]
  show _ ↔ decide (key b < key a) = true
  generalize key a = x
  generalize key b = y
  split <;> (try split) <;> simp <;> omega

end Builtins.Float
