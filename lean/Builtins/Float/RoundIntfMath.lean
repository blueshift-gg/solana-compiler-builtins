import Ieee754.Binary32.RoundToInt
import Builtins.Float.Round
import Builtins.Float.RoundIntMath
import Builtins.Float.RoundIntfSpec

/-!
# The f32 round-to-integer libcalls: shared lemmas (proved)

`floorf`, `ceilf`, `truncf`, `roundf` and `rintf` (`src/float/{floorf,…}.rs`) are the f32
twins of `floor` … `rint` (`RoundIntMath.lean`), on `k = x << 32`, the f32 bits `X` (the
low half of the argument register `x`) on top of a 64-bit register, and every path ends
in `>> 32`. With `E` the biased exponent and `j = 0x95 - E` (`149 - E`, wrapping), they
split into three ranges:

* `j < 23` (`127 ≤ E ≤ 149`, `1 ≤ |x| < 2^23`, `rif_keepNaN_general`): the result is
  `X / 2^k · 2^k + c · 2^k` with `k = j + 1 = 150 - E`, the fraction bits below the units
  bit cleared plus `c ≤ 1` units, `c` the model's `roundUp` of `q = m / 2^k` and
  `r = m mod 2^k` (`m = 2^23 + f`), which are `X / 2^k` (in parity, `rif_q_mod_two`) and
  `X mod 2^k` (`rif_r_eq`). A carry into the exponent field is the right encoding of the
  next power of two (`rif_roundExact_general`).
* `E > 149` (`|x| ≥ 2^23`, `±∞`, NaN; `rif_keepNaN_big`): the result is `X`.
* `E ≤ 126` (`|x| < 1`; `rif_keepNaN_small`): `±1` or `±0` with the sign of `X`, as
  `roundUp` says for `q = 0` and `r = m`.

The bit-level facts on the register: `rif_e_toNat` (the exponent field of the low half),
`rif_j_lt_iff`/`rif_j_toNat`/`rif_e_gt_iff` (the range tests and the shift count),
`rif_k_toNat` (`x << 32`), `rif_and_mask` (clearing the bits below `j + 33`),
`rif_sub_mask` (adding a unit `2^(j+33)`), `rif_ofNat_setWidth` (the zero-extended result).
-/

namespace Builtins.Float

open Ieee754 Ieee754.Binary32
open Ieee754.Binary64 (RoundDir roundUp log2_eq_of_bounds)

/-! ## Decoding by ranges (binary32) -/

/-- The sign of a binary32 pattern as the `Nat` bit. -/
theorem rif_signBit_sign (y : BitVec 32) : signBit (sign y) = y.toNat / 2 ^ 31 * 2 ^ 31 := by
  have := y.isLt
  unfold signBit sign
  by_cases h : 2 ^ 31 ≤ y.toNat
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

/-- A pattern is its sign, exponent field and fraction. -/
theorem rif_toNat_split (y : BitVec 32) :
    y.toNat = y.toNat / 2 ^ 31 * 2 ^ 31 + y.toNat / 2 ^ 23 % 2 ^ 8 * 2 ^ 23 + y.toNat % 2 ^ 23 := by
  have := y.isLt
  omega

theorem rif_decode_normal (y : BitVec 32) (h1 : 1 ≤ y.toNat / 2 ^ 23 % 2 ^ 8)
    (h2 : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 254) :
    decode y = .finite (sign y) (2 ^ 23 + y.toNat % 2 ^ 23)
      ((y.toNat / 2 ^ 23 % 2 ^ 8 : Nat) - 150) := by
  unfold decode biasedExp fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rif_isNaN_of_le (y : BitVec 32) (h : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 254) :
    isNaN y = false := by
  unfold isNaN decode biasedExp fraction
  simp only
  rw [ite_eq_right (by omega)]
  split <;> (try split) <;> simp

theorem rif_infBits_eq (y : BitVec 32) (h1 : y.toNat / 2 ^ 23 % 2 ^ 8 = 255)
    (h2 : y.toNat % 2 ^ 23 = 0) : infBits (sign y) = y := by
  apply BitVec.eq_of_toNat_eq
  unfold infBits
  rw [BitVec.toNat_ofNat, rif_signBit_sign]
  have := rif_toNat_split y
  have := y.isLt
  omega

/-! ## `|x| ≥ 2^23`, `±∞`, NaN: the operand -/

/-- For `E > 149` every direction returns the operand (NaN by `keepNaN32`). -/
theorem rif_keepNaN_big (dir : RoundDir) (y : BitVec 32) (h : 149 < y.toNat / 2 ^ 23 % 2 ^ 8) :
    keepNaN32 (roundToIntegral dir) y = y := by
  unfold keepNaN32
  by_cases hn : isNaN y = true
  · rw [ite_eq_left hn]
  rw [ite_eq_right hn]
  unfold roundToIntegral
  have hlt : y.toNat / 2 ^ 23 % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
  by_cases hI : y.toNat / 2 ^ 23 % 2 ^ 8 = 255
  · by_cases hf : y.toNat % 2 ^ 23 = 0
    · have hd : decode y = .inf (sign y) := by
        unfold decode biasedExp fraction; simp only; rw [ite_eq_left hI, ite_eq_left hf]
      rw [hd]; exact rif_infBits_eq y hI hf
    · exfalso; apply hn
      unfold isNaN decode biasedExp fraction; simp only; rw [ite_eq_left hI, ite_eq_right hf]; rfl
  · rw [rif_decode_normal y (by omega) (by omega)]
    simp only
    rw [ite_eq_left (by omega)]

/-! ## `1 ≤ |x| < 2^23`: clear the fraction, maybe add a unit -/

/-- The fraction bits below the units bit: `r = m mod 2^k = X mod 2^k`. -/
theorem rif_r_eq (X k : Nat) (hk : k ≤ 23) :
    (2 ^ 23 + X % 2 ^ 23) % 2 ^ k = X % 2 ^ k := by
  have h23 : 2 ^ 23 = 2 ^ k * 2 ^ (23 - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.add_mod, h23, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

/-- The units digit: `q mod 2 = (X / 2^k) mod 2` (for `k = 23`, `E = 127` is odd, as
`q = 1` is). -/
theorem rif_q_mod_two (y : BitVec 32) (hE1 : 127 ≤ y.toNat / 2 ^ 23 % 2 ^ 8)
    (hE2 : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 149) :
    (2 ^ 23 + y.toNat % 2 ^ 23) / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) % 2 =
      y.toNat / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) % 2 := by
  have hsplit := rif_toNat_split y
  generalize y.toNat / 2 ^ 23 % 2 ^ 8 = E at *
  generalize hS : y.toNat / 2 ^ 31 = S at *
  generalize hf : y.toNat % 2 ^ 23 = f at *
  generalize y.toNat = X at *
  subst hsplit
  generalize hk : 150 - E = k
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 23 := by omega
  have hpk := Nat.two_pow_pos k
  have h23 : 2 ^ 23 = 2 ^ (23 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have h31 : 2 ^ 31 = 2 ^ (31 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hq : (2 ^ 23 + f) / 2 ^ k = 2 ^ (23 - k) + f / 2 ^ k := by
    rw [h23, Nat.add_comm, Nat.add_mul_div_right _ _ hpk, Nat.add_comm]
  have hX : (S * 2 ^ 31 + E * 2 ^ 23 + f) / 2 ^ k =
      S * 2 ^ (31 - k) + E * 2 ^ (23 - k) + f / 2 ^ k := by
    rw [h31, h23, show S * (2 ^ (31 - k) * 2 ^ k) + E * (2 ^ (23 - k) * 2 ^ k) + f =
      f + (S * 2 ^ (31 - k) + E * 2 ^ (23 - k)) * 2 ^ k by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega,
      Nat.add_mul_div_right _ _ hpk]
    omega
  rw [hq, hX]
  by_cases hk23 : k = 23
  · subst hk23
    have hE : E = 127 := by omega
    subst hE
    have : f / 2 ^ 23 = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; simp; omega
  · have e1 : 2 ^ (23 - k) = 2 * 2 ^ (22 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    have e2 : 2 ^ (31 - k) = 2 * 2 ^ (30 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [e1, e2, Nat.mul_left_comm S 2, Nat.mul_left_comm E 2]
    omega

/-- The model on `1 ≤ |x| < 2^23`: round the magnitude `q + r / 2^k`. -/
theorem rif_roundToIntegral_general (dir : RoundDir) (y : BitVec 32)
    (hE1 : 127 ≤ y.toNat / 2 ^ 23 % 2 ^ 8) (hE2 : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 149) :
    roundToIntegral dir y =
      roundExact (sign y)
        ((2 ^ 23 + y.toNat % 2 ^ 23) / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) +
          if roundUp dir (sign y)
              ((2 ^ 23 + y.toNat % 2 ^ 23) / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8))
              ((2 ^ 23 + y.toNat % 2 ^ 23) % 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8))
              (2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8)) then 1 else 0) 0 := by
  unfold roundToIntegral
  rw [rif_decode_normal y (by omega) (by omega)]
  simp only
  rw [ite_eq_right (by omega), show (-((y.toNat / 2 ^ 23 % 2 ^ 8 : Nat) - 150 : Int)).toNat =
    150 - y.toNat / 2 ^ 23 % 2 ^ 8 by omega]

/-- Encoding the rounded integer: `q + c` (`c ≤ 1`) is the pattern `X` with the low `k`
bits cleared, plus `c` units `2^k`; a carry into the exponent field is the next power of
two. -/
theorem rif_roundExact_general (y : BitVec 32) (hE1 : 127 ≤ y.toNat / 2 ^ 23 % 2 ^ 8)
    (hE2 : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 149) (c : Nat) (hc : c ≤ 1) :
    roundExact (sign y)
        ((2 ^ 23 + y.toNat % 2 ^ 23) / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) + c) 0 =
      BitVec.ofNat 32 (y.toNat / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) *
          2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) +
        c * 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8)) := by
  have hsplit := rif_toNat_split y
  have hsb := rif_signBit_sign y
  have hY := y.isLt
  generalize y.toNat / 2 ^ 23 % 2 ^ 8 = E at *
  generalize hS : y.toNat / 2 ^ 31 = S at *
  generalize hf : y.toNat % 2 ^ 23 = f at *
  have hS1 : S ≤ 1 := by omega
  have hf1 : f < 2 ^ 23 := by omega
  generalize sign y = s at *
  generalize y.toNat = X at *
  subst hsplit
  generalize hk : 150 - E = k
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 23 := by omega
  have hpk := Nat.two_pow_pos k
  have h23 : 2 ^ 23 = 2 ^ (23 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have h31 : 2 ^ 31 = 2 ^ (31 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hq : (2 ^ 23 + f) / 2 ^ k = 2 ^ (23 - k) + f / 2 ^ k := by
    rw [h23, Nat.add_comm, Nat.add_mul_div_right _ _ hpk, Nat.add_comm]
  have hX : (S * 2 ^ 31 + E * 2 ^ 23 + f) / 2 ^ k * 2 ^ k =
      S * 2 ^ 31 + E * 2 ^ 23 + f / 2 ^ k * 2 ^ k := by
    rw [h31, h23, show S * (2 ^ (31 - k) * 2 ^ k) + E * (2 ^ (23 - k) * 2 ^ k) + f =
      f + (S * 2 ^ (31 - k) + E * 2 ^ (23 - k)) * 2 ^ k by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega,
      Nat.add_mul_div_right _ _ hpk, Nat.add_mul]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega
  rw [hX, hq]
  have hfq : f / 2 ^ k * 2 ^ k ≤ f := Nat.div_mul_le_self f _
  have hfq2 : f / 2 ^ k < 2 ^ (23 - k) := by
    apply (Nat.div_lt_iff_lt_mul hpk).2; rw [← h23]; exact hf1
  generalize hA : f / 2 ^ k = A at *
  generalize hP : 2 ^ k = P at *
  generalize hQ : 2 ^ (23 - k) = Q at *
  -- `N = Q + A + c`, the rounded integer; its binade decides the encoding.
  have hAP : A * P + c * P ≤ 2 ^ 23 := by
    have : (A + c) * P ≤ Q * P := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this; omega
  have hN : Q + A + c ≠ 0 := by
    have : 0 < Q := by rw [← hQ]; exact Nat.two_pow_pos _
    omega
  unfold roundExact
  rw [ite_eq_right hN]
  by_cases hcarry : A * P + c * P = 2 ^ 23
  · -- the next power of two, `2^(24-k)`: `log2 = 24 - k`, the significand `2^23`
    have hAc : A + c = Q := by
      have h1 : (A + c) * P = Q * P := by rw [Nat.add_mul]; omega
      exact Nat.eq_of_mul_eq_mul_right hpk h1
    have hL : Nat.log2 (Q + A + c) = 24 - k := by
      apply log2_eq_of_bounds
      · rw [show 24 - k = (23 - k) + 1 by omega, Nat.pow_succ, hQ]; omega
      · rw [show 24 - k + 1 = (23 - k) + 2 by omega, Nat.pow_add, hQ]; omega
    rw [hL]
    have hqt : quantum (((24 - k : Nat) : Int) + 0) = 1 - (k : Int) := by
      unfold quantum; omega
    simp only [hqt]
    rw [ite_eq_left (show (1 - (k : Int)) ≤ 0 by omega),
      show ((0 : Int) - (1 - (k : Int))).toNat = k - 1 by omega]
    have hm : (Q + A + c) * 2 ^ (k - 1) = 2 ^ 23 := by
      rw [show Q + A + c = 2 * Q by omega, ← hQ, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']
      congr 1; omega
    rw [hm]
    simp only [show ¬ (2 ^ 23 : Nat) = 2 ^ 24 by decide, ite_false]
    unfold pack
    rw [ite_eq_right (by decide)]
    simp only
    rw [ite_eq_right (by omega)]
    apply congrArg (BitVec.ofNat 32)
    rw [hsb, show (1 - (k : Int) + 150).toNat = E + 1 by omega]
    omega
  · -- the binade of `q`: `log2 = 23 - k`, the significand `N · 2^k`
    have hlt : A + c < Q := by
      have h1 : (A + c) * P < Q * P := by rw [Nat.add_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right h1
    have hL : Nat.log2 (Q + A + c) = 23 - k := by
      apply log2_eq_of_bounds
      · rw [hQ]; omega
      · rw [show 23 - k + 1 = (23 - k) + 1 by omega, Nat.pow_succ, hQ]; omega
    rw [hL]
    have hqt : quantum (((23 - k : Nat) : Int) + 0) = -(k : Int) := by
      unfold quantum; omega
    simp only [hqt]
    rw [ite_eq_left (show -(k : Int) ≤ 0 by omega),
      show ((0 : Int) - -(k : Int)).toNat = k by omega, hP]
    have hm : (Q + A + c) * P = 2 ^ 23 + (A * P + c * P) := by
      rw [Nat.add_mul, Nat.add_mul]; omega
    rw [hm]
    rw [ite_eq_right (by omega)]
    unfold pack
    rw [ite_eq_right (by omega)]
    simp only
    rw [ite_eq_right (by omega)]
    apply congrArg (BitVec.ofNat 32)
    rw [hsb, show (-(k : Int) + 150).toNat = E by omega]
    omega

/-- Adding `d < 2^k` before clearing the low `k` bits adds a unit exactly when the low
bits and `d` carry (`add_clear` of `RoundIntMath.lean`, restated for the f32 proofs). -/
theorem rif_add_clear (X d k : Nat) (hd : d < 2 ^ k) :
    (X + d) / 2 ^ k * 2 ^ k =
      X / 2 ^ k * 2 ^ k + (if 2 ^ k ≤ X % 2 ^ k + d then 1 else 0) * 2 ^ k :=
  add_clear X d k hd

/-! ## `|x| < 1`: `±1` or `±0` -/

/-- The model on `|x| < 1` (`E ≤ 126`): the magnitude is `0 + m / d`, `m` the significand
and `d = 2^(150 - E)` (`2^149` for subnormals and zeros). -/
theorem rif_roundToIntegral_small (dir : RoundDir) (y : BitVec 32)
    (hE : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 126) :
    roundToIntegral dir y =
      let m := if y.toNat / 2 ^ 23 % 2 ^ 8 = 0 then y.toNat % 2 ^ 23 else 2 ^ 23 + y.toNat % 2 ^ 23
      let d := 2 ^ (if y.toNat / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - y.toNat / 2 ^ 23 % 2 ^ 8)
      if roundUp dir (sign y) 0 m d then roundExact (sign y) 1 0 else zeroBits (sign y) := by
  have hf := Nat.mod_lt y.toNat (show 0 < 2 ^ 23 by decide)
  unfold roundToIntegral
  by_cases hz : y.toNat / 2 ^ 23 % 2 ^ 8 = 0
  · by_cases hf0 : y.toNat % 2 ^ 23 = 0
    · have hd : decode y = .zero (sign y) := by
        unfold decode biasedExp fraction; simp only
        rw [ite_eq_right (by omega), ite_eq_left hz, ite_eq_left hf0]
      rw [hd]; simp only [hz, hf0, ite_true]
      cases dir <;> simp [roundUp]
    · have hd : decode y = .finite (sign y) (y.toNat % 2 ^ 23) (-149) := by
        unfold decode biasedExp fraction; simp only
        rw [ite_eq_right (by omega), ite_eq_left hz, ite_eq_right hf0]
      rw [hd]; simp only [hz, ite_true]
      rw [ite_eq_right (by omega), show (-(-149 : Int)).toNat = 149 by rfl]
      have hlt : y.toNat % 2 ^ 23 < 2 ^ 149 :=
        Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by decide))
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.zero_add]
      split <;> simp_all [roundExact]
  · rw [rif_decode_normal y (by omega) (by omega)]
    simp only [hz, ite_false]
    rw [ite_eq_right (by omega), show (-((y.toNat / 2 ^ 23 % 2 ^ 8 : Nat) - 150 : Int)).toNat =
      150 - y.toNat / 2 ^ 23 % 2 ^ 8 by omega]
    have hlt : 2 ^ 23 + y.toNat % 2 ^ 23 < 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) :=
      Nat.lt_of_lt_of_le (by omega : 2 ^ 23 + y.toNat % 2 ^ 23 < 2 ^ 24)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.zero_add]
    split <;> simp_all [roundExact]

/-- `±1` (binary32). -/
theorem rif_roundExact_one (s : Bool) :
    roundExact s 1 0 = if s then 0xbf800000#32 else 0x3f800000#32 := by
  cases s <;> decide

/-! ## The three ranges through `keepNaN32` -/

/-- `1 ≤ |x| < 2^23`: the spec's result, given the unit count `c` the direction adds. -/
theorem rif_keepNaN_general (dir : RoundDir) (y : BitVec 32)
    (hE1 : 127 ≤ y.toNat / 2 ^ 23 % 2 ^ 8) (hE2 : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 149)
    (c : Nat) (hc : c ≤ 1)
    (hup : (if roundUp dir (sign y)
              ((2 ^ 23 + y.toNat % 2 ^ 23) / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8))
              (y.toNat % 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8))
              (2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8)) then 1 else 0) = c) :
    keepNaN32 (roundToIntegral dir) y =
      BitVec.ofNat 32 (y.toNat / 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) *
          2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8) +
        c * 2 ^ (150 - y.toNat / 2 ^ 23 % 2 ^ 8)) := by
  unfold keepNaN32
  rw [ite_eq_right (by rw [rif_isNaN_of_le y (by omega)]; simp),
    rif_roundToIntegral_general dir y hE1 hE2, rif_r_eq _ _ (by omega), hup]
  exact rif_roundExact_general y hE1 hE2 c hc

/-- `|x| < 1`: the spec's result is `±1` if the direction rounds the magnitude up, else
`±0`. -/
theorem rif_keepNaN_small (dir : RoundDir) (y : BitVec 32)
    (hE : y.toNat / 2 ^ 23 % 2 ^ 8 ≤ 126) :
    keepNaN32 (roundToIntegral dir) y =
      let m := if y.toNat / 2 ^ 23 % 2 ^ 8 = 0 then y.toNat % 2 ^ 23 else 2 ^ 23 + y.toNat % 2 ^ 23
      let d := 2 ^ (if y.toNat / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - y.toNat / 2 ^ 23 % 2 ^ 8)
      if roundUp dir (sign y) 0 m d then roundExact (sign y) 1 0 else zeroBits (sign y) := by
  unfold keepNaN32
  rw [ite_eq_right (by rw [rif_isNaN_of_le y (by omega)]; simp), rif_roundToIntegral_small dir y hE]

/-! ## Bit-level facts on the argument register -/

theorem rif_f32_toNat (x : BitVec 64) : (f32Arg x).toNat = x.toNat % 2 ^ 32 := by
  simp [f32Arg, BitVec.toNat_setWidth]

/-- The exponent field of the low half, as the bytecode extracts it. -/
theorem rif_e_toNat (x : BitVec 64) :
    ((x >>> 23) &&& 0xff#64).toNat = x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0xff#64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem rif_e_lt (x : BitVec 64) : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 < 256 :=
  Nat.mod_lt _ (by decide)

/-- The range test `j < 23` is `127 ≤ E ≤ 149`. -/
theorem rif_j_lt_iff (x : BitVec 64) :
    0x95#64 - ((x >>> 23) &&& 0xff#64) < 0x17#64 ↔
      127 ≤ x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ∧ x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≤ 149 := by
  have h := rif_e_lt x
  rw [BitVec.lt_def, BitVec.toNat_sub, rif_e_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

theorem rif_j_toNat (x : BitVec 64) (h1 : 127 ≤ x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)
    (h : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≤ 149) :
    (0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64 = 149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 := by
  rw [BitVec.toNat_sub, rif_e_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `E > 149` as the bytecode tests it. -/
theorem rif_e_gt_iff (x : BitVec 64) :
    0x95#64 < (x >>> 23) &&& 0xff#64 ↔ 149 < x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 := by
  rw [BitVec.lt_def, rif_e_toNat]; simp

/-- `k = x << 32`: the low half on top. -/
theorem rif_k_toNat (x : BitVec 64) : (x <<< 32).toNat = x.toNat % 2 ^ 32 * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- `allOnes << n` clears the low `n` bits. -/
theorem rif_and_allOnes_shl (n : Nat) (hn : n < 64) (y : BitVec 64) :
    ((BitVec.allOnes 64 <<< n) &&& y).toNat = y.toNat / 2 ^ n * 2 ^ n := by
  have : (BitVec.allOnes 64 <<< n) &&& y = (y >>> n) <<< n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes]
    by_cases h1 : i < n
    · simp [h1]
    · simp [h1, hi, show i - n < 64 by omega, show n + (i - n) = i by omega,
        BitVec.getLsbD_eq_getElem]
  rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have := y.isLt
  have := Nat.div_mul_le_self y.toNat (2 ^ n)
  omega

/-- The mask `-2 << 32 << j` clears the bits below `j + 33`. -/
theorem rif_and_mask (j : Nat) (hj : j < 31) (y : BitVec 64) :
    ((0xfffffffe00000000#64 <<< j) &&& y).toNat = y.toNat / 2 ^ (j + 33) * 2 ^ (j + 33) := by
  rw [show (0xfffffffe00000000#64) = BitVec.allOnes 64 <<< 33 by decide, ← BitVec.shiftLeft_add,
    Nat.add_comm 33 j]
  exact rif_and_allOnes_shl _ (by omega) y

/-- The mask is `2^64 - 2^(j+33)`. -/
theorem rif_mask_toNat (j : Nat) (hj : j < 31) :
    (0xfffffffe00000000#64 <<< j).toNat = 2 ^ 64 - 2 ^ (j + 33) := by
  rw [show (0xfffffffe00000000#64) = BitVec.allOnes 64 <<< 33 by decide, ← BitVec.shiftLeft_add,
    Nat.add_comm 33 j, BitVec.toNat_shiftLeft, BitVec.toNat_allOnes, Nat.shiftLeft_eq]
  have h1 := Nat.two_pow_pos (j + 33)
  have h2 : 2 ^ (j + 33) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  generalize 2 ^ (j + 33) = P at *
  omega

/-- Subtracting the mask adds one unit `2^(j+33)`. -/
theorem rif_sub_mask (t : BitVec 64) (j : Nat) (hj : j < 31) :
    (t - (0xfffffffe00000000#64 <<< j)).toNat = (t.toNat + 2 ^ (j + 33)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, rif_mask_toNat j hj]
  have := Nat.two_pow_pos (j + 33)
  have : 2 ^ (j + 33) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  generalize 2 ^ (j + 33) = P at *
  omega

/-- `2^(j+32)`, as the bytecode builds it (`1 << 32 << j`). -/
theorem rif_half_toNat : ∀ j, j < 32 → (0x100000000#64 <<< j).toNat = 2 ^ (j + 32) := by
  decide +kernel

/-- A 32-bit result, zero-extended. -/
theorem rif_ofNat_setWidth (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

/-- `(X · 2^32) / 2^(j+33) · 2^(j+33) >>> 32` is `X / 2^(j+1) · 2^(j+1)`. -/
theorem rif_top_clear (X j : Nat) :
    X * 2 ^ 32 / 2 ^ (j + 33) * 2 ^ (j + 33) / 2 ^ 32 = X / 2 ^ (j + 1) * 2 ^ (j + 1) := by
  rw [show j + 33 = (j + 1) + 32 by omega, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 32),
    ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos 32)]

/-- `x &&& 2^63` (`x = k`, the low half on top) `>>> 32` is `±0` with the sign of the low
half, zero-extended. -/
theorem rif_sign_zero (x : BitVec 64) :
    ((x <<< 32) &&& 0x8000000000000000#64) >>> 32 = (zeroBits (sign (f32Arg x))).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.and_comm,
    show (0x8000000000000000#64) = BitVec.allOnes 64 <<< 63 by decide,
    rif_and_allOnes_shl 63 (by omega), rif_k_toNat]
  unfold zeroBits
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, rif_signBit_sign, rif_f32_toNat]
  have := x.isLt
  omega

/-- The fraction bits below the units bit cleared, on `k = x << 32`: the low half with its
bits below `j + 1` cleared, on top. -/
theorem rif_clear_k (x : BitVec 64) (j : Nat) (hj : j < 31) :
    ((0xfffffffe00000000#64 <<< j) &&& (x <<< 32)).toNat =
      x.toNat % 2 ^ 32 / 2 ^ (j + 1) * 2 ^ (j + 1) * 2 ^ 32 := by
  rw [rif_and_mask j hj, rif_k_toNat, show j + 33 = (j + 1) + 32 by omega, Nat.pow_add,
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 32), Nat.mul_assoc]

/-- A value `v · 2^32` on top, back down. -/
theorem rif_down (z : BitVec 64) (v : Nat) (h : z.toNat = v * 2 ^ 32) :
    (z >>> 32).toNat = v := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h,
    Nat.mul_div_cancel _ (Nat.two_pow_pos 32)]

/-- A finite `|x| < 2^24` has `X + 2^23 < 2^32` (no carry out of the pattern). -/
theorem rif_room (x : BitVec 64) (h : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≤ 150) :
    x.toNat % 2 ^ 32 + 2 ^ 23 < 2 ^ 32 := by
  omega

/-- The signed test against `-0`'s successor on top (`if 0x8000000100000000 s> k`). -/
theorem rif_slt_negzero (z : BitVec 64) :
    z.slt 0x8000000100000000#64 = decide (2 ^ 63 ≤ z.toNat ∧ z.toNat < 2 ^ 63 + 2 ^ 32) := by
  have := z.isLt
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond]
  simp
  omega

/-! ## The three ranges on the register (`roundfResult`) -/

theorem rif_sign_f32 (x : BitVec 64) : sign (f32Arg x) = decide (2 ^ 31 ≤ x.toNat % 2 ^ 32) := by
  unfold sign; rw [rif_f32_toNat]

/-- `1 ≤ |x| < 2^23`, on the register: `X / 2^k · 2^k + c · 2^k`, zero-extended. -/
theorem rif_result_general (dir : RoundDir) (x : BitVec 64)
    (hE1 : 127 ≤ x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) (hE2 : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≤ 149)
    (c : Nat) (hc : c ≤ 1)
    (hup : (if roundUp dir (decide (2 ^ 31 ≤ x.toNat % 2 ^ 32))
              ((2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 23) / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8))
              (x.toNat % 2 ^ 32 % 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8))
              (2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) then 1 else 0) = c) :
    roundfResult (roundToIntegral dir) x =
      BitVec.ofNat 64 (x.toNat % 2 ^ 32 / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) *
          2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) +
        c * 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) := by
  have hy := rif_f32_toNat x
  have hs := rif_sign_f32 x
  unfold roundfResult
  rw [← hy] at hE1 hE2 hup ⊢
  rw [show decide (2 ^ 31 ≤ (f32Arg x).toNat) = sign (f32Arg x) from rfl] at hup
  rw [rif_keepNaN_general dir _ hE1 hE2 c hc hup]
  apply rif_ofNat_setWidth
  have hroom : (f32Arg x).toNat + 2 ^ 23 < 2 ^ 32 := by rw [hy]; exact rif_room x (by omega)
  have := Nat.div_mul_le_self (f32Arg x).toNat (2 ^ (150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8))
  have : 2 ^ (150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8) ≤ 2 ^ 23 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have : c * 2 ^ (150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8) ≤
      2 ^ (150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8) := by
    calc c * 2 ^ (150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8)
        ≤ 1 * 2 ^ (150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8) := Nat.mul_le_mul_right _ hc
      _ = _ := Nat.one_mul _
  omega

/-- `|x| ≥ 2^23`, `±∞`, NaN, on the register: the low half, zero-extended. -/
theorem rif_result_big (dir : RoundDir) (x : BitVec 64)
    (h : 149 < x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) :
    roundfResult (roundToIntegral dir) x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  have hy := rif_f32_toNat x
  unfold roundfResult
  rw [← hy] at h
  rw [rif_keepNaN_big dir _ h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hy] <;> omega

theorem rif_small_aux (b s : Bool) :
    (if b = true then roundExact s 1 0 else zeroBits s).setWidth 64 =
      if b = true then (if s = true then 0xbf800000#64 else 0x3f800000#64)
      else (if s = true then 0x80000000#64 else 0#64) := by
  cases b <;> cases s <;> decide

/-- `|x| < 1`, on the register: `±1` or `±0` with the sign of the low half. -/
theorem rif_result_small (dir : RoundDir) (x : BitVec 64)
    (hE : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≤ 126) :
    roundfResult (roundToIntegral dir) x =
      if roundUp dir (decide (2 ^ 31 ≤ x.toNat % 2 ^ 32)) 0
          (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then x.toNat % 2 ^ 32 % 2 ^ 23
            else 2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 23)
          (2 ^ (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then 149
            else 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) = true then
        (if decide (2 ^ 31 ≤ x.toNat % 2 ^ 32) = true then 0xbf800000#64 else 0x3f800000#64)
      else (if decide (2 ^ 31 ≤ x.toNat % 2 ^ 32) = true then 0x80000000#64 else 0#64) := by
  have hy := rif_f32_toNat x
  have hs := rif_sign_f32 x
  unfold roundfResult
  rw [← hy] at hE ⊢
  rw [rif_keepNaN_small dir _ hE, hs, hy]
  exact rif_small_aux _ _

/-- The sign bit of `k = x << 32` (`k &&& 2^63`). -/
theorem rif_k_sign (x : BitVec 64) :
    (x <<< 32) &&& 0x8000000000000000#64 =
      if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then 0x8000000000000000#64 else 0#64 := by
  have h : ((x <<< 32) &&& 0x8000000000000000#64).toNat = x.toNat % 2 ^ 32 / 2 ^ 31 * 2 ^ 63 := by
    rw [BitVec.and_comm, show (0x8000000000000000#64) = BitVec.allOnes 64 <<< 63 by decide,
      rif_and_allOnes_shl 63 (by omega), rif_k_toNat]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [h]
  split <;> simp <;> omega

/-- `±1` on top with the sign of `k`, back down (`(k &&& 2^63 ||| 1.0) >>> 32`). -/
theorem rif_k_sign_one (x : BitVec 64) :
    (((x <<< 32) &&& 0x8000000000000000#64) ||| 0x3f80000000000000#64) >>> 32 =
      if 2 ^ 31 ≤ x.toNat % 2 ^ 32 then 0xbf800000#64 else 0x3f800000#64 := by
  rw [rif_k_sign]; split <;> decide

/-- The mask on a value `V · 2^32`: `V` with its bits below `j + 1` cleared, on top. -/
theorem rif_clear_top (z : BitVec 64) (V j : Nat) (hz : z.toNat = V * 2 ^ 32) (hj : j < 31) :
    ((0xfffffffe00000000#64 <<< j) &&& z).toNat = V / 2 ^ (j + 1) * 2 ^ (j + 1) * 2 ^ 32 := by
  rw [rif_and_mask j hj, hz, show j + 33 = (j + 1) + 32 by omega, Nat.pow_add,
    Nat.mul_div_mul_right _ _ (Nat.two_pow_pos 32), Nat.mul_assoc]

/-- The units digit on the register (`rif_q_mod_two` of the low half). -/
theorem rif_q_mod_two_x (x : BitVec 64) (hE1 : 127 ≤ x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)
    (hE2 : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≤ 149) :
    (2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 23) / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) % 2 =
      x.toNat % 2 ^ 32 / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) % 2 := by
  have h := rif_q_mod_two (f32Arg x)
  rw [rif_f32_toNat] at h
  exact h hE1 hE2

/-- Dividing `n · D + e` (`e < D`) by `B · D`. -/
theorem rif_div_mul_add (n D e B : Nat) (he : e < D) :
    (n * D + e) / (B * D) = n / B := by
  have hD : 0 < D := by omega
  rw [Nat.mul_comm B D, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_comm n D,
    Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt he, Nat.zero_add]

/-- `rintf`'s shift back, `0xb6 - E` (`182 - E = j + 33`). -/
theorem rif_s_toNat (x : BitVec 64) (h1 : 127 ≤ x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)
    (h : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≤ 149) :
    (0xb6#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64 = 182 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 := by
  rw [BitVec.toNat_sub, rif_e_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

/-- `rintf`'s rounding on `u = X · 2^(32-j)` (`k >> j`: the units bit at 33, the half at 32):
adding the units bit `o` and `2^32 - 1` and dropping the bits below 33 is adding
`2^j - 1 + o` to `X` and dropping the bits below `j + 1`. -/
theorem rif_rint_core (X J : Nat) (hJ : J ≤ 22) :
    X * 2 ^ (32 - J) / 2 ^ 33 % 2 = X / 2 ^ (J + 1) % 2 ∧
    (X * 2 ^ (32 - J) + X / 2 ^ (J + 1) % 2 + (2 ^ 32 - 1)) / 2 ^ 33 =
      (X + (2 ^ J - 1 + X / 2 ^ (J + 1) % 2)) / 2 ^ (J + 1) := by
  have hD := Nat.two_pow_pos (32 - J)
  have hJp := Nat.two_pow_pos J
  have h33 : 2 ^ 33 = 2 ^ (J + 1) * 2 ^ (32 - J) := by rw [← Nat.pow_add]; congr 1; omega
  have h32 : 2 ^ 32 = 2 ^ J * 2 ^ (32 - J) := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨by rw [h33, Nat.mul_div_mul_right _ _ hD], ?_⟩
  have ho : X / 2 ^ (J + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize X / 2 ^ (J + 1) % 2 = o at *
  rw [h33, h32]
  generalize 2 ^ (32 - J) = D at *
  generalize 2 ^ J = P at *
  rcases (by omega : o = 0 ∨ o = 1) with h | h <;> subst h
  · -- `(X + P - 1) · D + (D - 1)`
    have : X * D + 0 + (P * D - 1) = (X + (P - 1 + 0)) * D + (D - 1) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.sub_mul, Nat.one_mul]
      have : D ≤ P * D := Nat.le_mul_of_pos_left D hJp
      omega
    rw [this, rif_div_mul_add _ _ _ _ (by omega)]
  · have : X * D + 1 + (P * D - 1) = (X + (P - 1 + 1)) * D + 0 := by
      rw [Nat.add_mul, show P - 1 + 1 = P by omega]
      have : D ≤ P * D := Nat.le_mul_of_pos_left D hJp
      omega
    rw [this, rif_div_mul_add _ _ _ _ hD]

theorem rif_pow_split (a b : Nat) (h : a ≤ b) : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by
  rw [← Nat.pow_add]; congr 1; omega

end Builtins.Float
