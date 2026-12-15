import Ieee754.Binary64.RoundToInt
import Builtins.Float.Round
import Builtins.Float.RoundIntSpec

/-!
# The round-to-integer libcalls: shared lemmas (proved)

`floor`, `ceil`, `trunc`, `round` and `rint` (`src/float/{floor,ceil,trunc,round,rint}.rs`)
share their shape: with `E` the biased exponent of the operand `x` and
`j = 0x432 - E` (`1074 - E`, wrapping), they split into three ranges:

* `j < 52` (`1023 ≤ E ≤ 1074`, `1 ≤ |x| < 2^52`, `general_*`): the result is the bit
  pattern `X` with its `k = j + 1 = 1075 - E` fraction bits below the units bit cleared
  (the mask `-2 << j`), plus one unit `2^k` when the direction rounds the magnitude up:
  `X / 2^k · 2^k + c · 2^k`. `roundToIntegral_general` shows that this is the model,
  with `c` the model's `roundUp` of `q = m / 2^k` and `r = m mod 2^k` (`m = 2^52 + f`),
  which are `X / 2^k` (in parity, `q_mod_two`) and `X mod 2^k` (`r_eq`). A carry into
  the exponent field (`q + 1 = 2^(53 - k)`) is the right encoding of the next power of
  two.
* `E > 1074` (`|x| ≥ 2^52`, `±∞`, NaN; `big`): the result is `x` (`keepNaN_big`).
* `E ≤ 1022` (`|x| < 1`; `small`): `±1` or `±0` with the sign of `x`
  (`roundToIntegral_small`), as `roundUp` says for `q = 0` and `r = m`.

The bit-level facts: `e_toNat` (the exponent field), `j_lt_iff`/`j_toNat` (the range
test and the shift count), `and_mask` (clearing the low `j + 1` bits).
-/

namespace Builtins.Float

open Ieee754.Binary64

/-! ## Bit-level facts -/

theorem e_toNat (x : BitVec 64) :
    ((x >>> 52) &&& 0x7ff#64).toNat = x.toNat / 2 ^ 52 % 2 ^ 11 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0x7ff#64).toNat = 2 ^ 11 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem e_lt (x : BitVec 64) : x.toNat / 2 ^ 52 % 2 ^ 11 < 2048 := Nat.mod_lt _ (by decide)

/-- The range test `j < 52` is `1023 ≤ E ≤ 1074`. -/
theorem j_lt_iff (x : BitVec 64) :
    0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64 ↔
      1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1074 := by
  have h := e_lt x
  rw [BitVec.lt_def, BitVec.toNat_sub, e_toNat]
  simp only [BitVec.toNat_ofNat]
  omega

theorem j_toNat (x : BitVec 64) (h1 : 1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11)
    (h : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1074) :
    (0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64 = 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 := by
  rw [BitVec.toNat_sub, e_toNat]
  simp only [BitVec.toNat_ofNat]
  have : (2 ^ 64 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1074 % 2 ^ 64) % 2 ^ 64 =
      1074 - x.toNat / 2 ^ 52 % 2 ^ 11 := by omega
  rw [this]
  omega

/-- `E > 1074` as the bytecode tests it. -/
theorem e_gt_iff (x : BitVec 64) :
    0x432#64 < (x >>> 52) &&& 0x7ff#64 ↔ 1074 < x.toNat / 2 ^ 52 % 2 ^ 11 := by
  rw [BitVec.lt_def, e_toNat]; simp

/-- `mask &&& y` with `mask = -2 << j` clears the low `j + 1` bits of `y`. -/
theorem and_mask (j : Nat) (hj : j < 63) (y : BitVec 64) :
    ((0xfffffffffffffffe#64 <<< j) &&& y).toNat = y.toNat / 2 ^ (j + 1) * 2 ^ (j + 1) := by
  have : (0xfffffffffffffffe#64 <<< j) &&& y = (y >>> (j + 1)) <<< (j + 1) := by
    have : (0xfffffffffffffffe#64) = BitVec.allOnes 64 <<< 1 := by decide
    rw [this]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes]
    by_cases h1 : i < j + 1
    · simp [h1]
      omega
    · simp [h1, hi]
      rw [show j + 1 + (i - (j + 1)) = i by omega]
      simp [show ¬ i < j by omega, show i - j < 64 by omega, show i - j ≠ 0 by omega,
        show i - j - 1 < 64 by omega, hi]
  rw [this, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  have := y.isLt
  have := Nat.div_mul_le_self y.toNat (2 ^ (j + 1))
  omega

/-- The mask `-2 << j` is `2^64 - 2^(j+1)` (checked for each `j` in the kernel). -/
theorem mask_toNat : ∀ j, j < 63 →
    (0xfffffffffffffffe#64 <<< j).toNat = 2 ^ 64 - 2 ^ (j + 1) := by
  decide +kernel

/-- Subtracting the mask adds one unit `2^(j+1)`. -/
theorem sub_mask (t : BitVec 64) (j : Nat) (hj : j < 63) :
    (t - (0xfffffffffffffffe#64 <<< j)).toNat = (t.toNat + 2 ^ (j + 1)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub, mask_toNat j hj]
  have := Nat.two_pow_pos (j + 1)
  have : 2 ^ (j + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  congr 1; omega

/-- `2^j`, as the bytecode builds it (`1 << j`). -/
theorem one_shl_toNat : ∀ j, j < 64 → (1#64 <<< j).toNat = 2 ^ j := by
  decide +kernel

/-- `2^j - 1`, as the bytecode builds it (`!(-1 << j)`). -/
theorem low_ones_toNat : ∀ j, j < 64 →
    ((0xffffffffffffffff#64 <<< j) ^^^ 0xffffffffffffffff#64).toNat = 2 ^ j - 1 := by
  decide +kernel

/-- Bit `j + 1` of `x`, as the bytecode extracts it (`x >> j >> 1 & 1`). -/
theorem odd_toNat (x : BitVec 64) (j : Nat) :
    (((x >>> j) >>> 1) &&& 1#64).toNat = x.toNat / 2 ^ (j + 1) % 2 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
    show (1#64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- The signed tests the bytecode makes (`if r1 s> -1`, `if 0 s> r1`, `if r1 s> 0`). -/
theorem slt_neg_one (x : BitVec 64) : (0xffffffffffffffff#64).slt x = decide (x.toNat < 2 ^ 63) := by
  have := x.isLt
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp
  omega
theorem slt_zero (x : BitVec 64) : x.slt 0#64 = decide (2 ^ 63 ≤ x.toNat) := by
  have := x.isLt
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp
  omega
theorem zero_slt (x : BitVec 64) : (0#64).slt x = decide (0 < x.toNat ∧ x.toNat < 2 ^ 63) := by
  have := x.isLt
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
  simp
  omega

/-! ## Decoding by ranges -/

/-- The sign of a pattern as the `Nat` bit. -/
theorem signBit_sign (x : BitVec 64) : signBit (sign x) = x.toNat / 2 ^ 63 * 2 ^ 63 := by
  have := x.isLt
  unfold signBit sign
  by_cases h : 2 ^ 63 ≤ x.toNat
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; omega

/-- A pattern is its sign, exponent field and fraction. -/
theorem toNat_split (x : BitVec 64) :
    x.toNat = x.toNat / 2 ^ 63 * 2 ^ 63 + x.toNat / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 + x.toNat % 2 ^ 52 := by
  have := x.isLt
  omega

theorem decode_normal (x : BitVec 64) (h1 : 1 ≤ x.toNat / 2 ^ 52 % 2 ^ 11)
    (h2 : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 2046) :
    decode x = .finite (sign x) (2 ^ 52 + x.toNat % 2 ^ 52)
      ((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075) := by
  unfold decode biasedExp fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem isNaN_of_le (x : BitVec 64) (h : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 2046) : isNaN x = false := by
  unfold isNaN decode biasedExp fraction
  simp only
  rw [ite_eq_right (by omega)]
  split <;> (try split) <;> simp

/-! ## `|x| ≥ 2^52`, `±∞`, NaN: the operand -/

theorem infBits_eq (x : BitVec 64) (h1 : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047)
    (h2 : x.toNat % 2 ^ 52 = 0) : infBits (sign x) = x := by
  apply BitVec.eq_of_toNat_eq
  unfold infBits
  rw [BitVec.toNat_ofNat, signBit_sign]
  have := toNat_split x
  have := x.isLt
  omega

/-- For `E > 1074` every direction returns the operand (NaN by `keepNaN`). -/
theorem keepNaN_big (dir : RoundDir) (x : BitVec 64) (h : 1074 < x.toNat / 2 ^ 52 % 2 ^ 11) :
    keepNaN (roundToIntegral dir) x = x := by
  unfold keepNaN
  by_cases hn : isNaN x = true
  · rw [ite_eq_left hn]
  rw [ite_eq_right hn]
  unfold roundToIntegral
  have hlt := e_lt x
  by_cases hI : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047
  · by_cases hf : x.toNat % 2 ^ 52 = 0
    · have hd : decode x = .inf (sign x) := by
        unfold decode biasedExp fraction; simp only; rw [ite_eq_left hI, ite_eq_left hf]
      rw [hd]; exact infBits_eq x hI hf
    · exfalso; apply hn
      unfold isNaN decode biasedExp fraction; simp only; rw [ite_eq_left hI, ite_eq_right hf]; rfl
  · rw [decode_normal x (by omega) (by omega)]
    simp only
    rw [ite_eq_left (by omega)]

/-! ## `1 ≤ |x| < 2^52`: clear the fraction, maybe add a unit -/

/-- The fraction bits below the units bit: `r = m mod 2^k = X mod 2^k`. -/
theorem r_eq (X k : Nat) (hk : k ≤ 52) :
    (2 ^ 52 + X % 2 ^ 52) % 2 ^ k = X % 2 ^ k := by
  have h52 : 2 ^ 52 = 2 ^ k * 2 ^ (52 - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [Nat.add_mod, h52, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

/-- The units digit: `q mod 2 = (X / 2^k) mod 2` (for `k = 52`, `E = 1023` is odd, as
`q = 1` is). -/
theorem q_mod_two (x : BitVec 64) (hE1 : 1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11)
    (hE2 : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1074) :
    (2 ^ 52 + x.toNat % 2 ^ 52) / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) % 2 =
      x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) % 2 := by
  have hsplit := toNat_split x
  generalize x.toNat / 2 ^ 52 % 2 ^ 11 = E at *
  generalize hS : x.toNat / 2 ^ 63 = S at *
  generalize hf : x.toNat % 2 ^ 52 = f at *
  generalize x.toNat = X at *
  subst hsplit
  generalize hk : 1075 - E = k
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 52 := by omega
  have hpk := Nat.two_pow_pos k
  have h52 : 2 ^ 52 = 2 ^ (52 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have h63 : 2 ^ 63 = 2 ^ (63 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hq : (2 ^ 52 + f) / 2 ^ k = 2 ^ (52 - k) + f / 2 ^ k := by
    rw [h52, Nat.add_comm, Nat.add_mul_div_right _ _ hpk, Nat.add_comm]
  have hX : (S * 2 ^ 63 + E * 2 ^ 52 + f) / 2 ^ k =
      S * 2 ^ (63 - k) + E * 2 ^ (52 - k) + f / 2 ^ k := by
    rw [h63, h52, show S * (2 ^ (63 - k) * 2 ^ k) + E * (2 ^ (52 - k) * 2 ^ k) + f =
      f + (S * 2 ^ (63 - k) + E * 2 ^ (52 - k)) * 2 ^ k by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega,
      Nat.add_mul_div_right _ _ hpk]
    omega
  rw [hq, hX]
  by_cases hk52 : k = 52
  · subst hk52
    have hE : E = 1023 := by omega
    subst hE
    have : f / 2 ^ 52 = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; simp; omega
  · have e1 : 2 ^ (52 - k) = 2 * 2 ^ (51 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    have e2 : 2 ^ (63 - k) = 2 * 2 ^ (62 - k) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [e1, e2, Nat.mul_left_comm S 2, Nat.mul_left_comm E 2]
    omega

/-- The model on `1 ≤ |x| < 2^52`: round the magnitude `q + r / 2^k`. -/
theorem roundToIntegral_general (dir : RoundDir) (x : BitVec 64)
    (hE1 : 1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11) (hE2 : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1074) :
    roundToIntegral dir x =
      roundExact (sign x)
        ((2 ^ 52 + x.toNat % 2 ^ 52) / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) +
          if roundUp dir (sign x)
              ((2 ^ 52 + x.toNat % 2 ^ 52) / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11))
              ((2 ^ 52 + x.toNat % 2 ^ 52) % 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11))
              (2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) then 1 else 0) 0 := by
  unfold roundToIntegral
  rw [decode_normal x (by omega) (by omega)]
  simp only
  rw [ite_eq_right (by omega), show (-((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075 : Int)).toNat =
    1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega]

/-- Encoding the rounded integer: `q + c` (`c ≤ 1`) is the pattern `X` with the low `k`
bits cleared, plus `c` units `2^k`; a carry into the exponent field is the next power of
two. -/
theorem roundExact_general (x : BitVec 64) (hE1 : 1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11)
    (hE2 : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1074) (c : Nat) (hc : c ≤ 1) :
    roundExact (sign x)
        ((2 ^ 52 + x.toNat % 2 ^ 52) / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) + c) 0 =
      BitVec.ofNat 64 (x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) *
          2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) +
        c * 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) := by
  have hsplit := toNat_split x
  have hsb := signBit_sign x
  generalize x.toNat / 2 ^ 52 % 2 ^ 11 = E at *
  generalize hS : x.toNat / 2 ^ 63 = S at *
  generalize hf : x.toNat % 2 ^ 52 = f at *
  have hS1 : S ≤ 1 := by have := x.isLt; omega
  have hf1 : f < 2 ^ 52 := by rw [← hf]; exact Nat.mod_lt _ (by decide)
  generalize sign x = s at *
  generalize x.toNat = X at *
  subst hsplit
  generalize hk : 1075 - E = k
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 52 := by omega
  have hpk := Nat.two_pow_pos k
  -- `N = (q + c) · 2^k`, the exact significand at exponent `-k`.
  have h52 : 2 ^ 52 = 2 ^ (52 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have h53 : 2 ^ 53 = 2 ^ (53 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have h63 : 2 ^ 63 = 2 ^ (63 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hq : (2 ^ 52 + f) / 2 ^ k = 2 ^ (52 - k) + f / 2 ^ k := by
    rw [h52, Nat.add_comm, Nat.add_mul_div_right _ _ hpk, Nat.add_comm]
  have hX : (S * 2 ^ 63 + E * 2 ^ 52 + f) / 2 ^ k * 2 ^ k =
      S * 2 ^ 63 + E * 2 ^ 52 + f / 2 ^ k * 2 ^ k := by
    rw [h63, h52, show S * (2 ^ (63 - k) * 2 ^ k) + E * (2 ^ (52 - k) * 2 ^ k) + f =
      f + (S * 2 ^ (63 - k) + E * 2 ^ (52 - k)) * 2 ^ k by
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega,
      Nat.add_mul_div_right _ _ hpk, Nat.add_mul]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]; omega
  rw [hX, hq]
  have hfq : f / 2 ^ k * 2 ^ k ≤ f := Nat.div_mul_le_self f _
  have hfq2 : f / 2 ^ k < 2 ^ (52 - k) := by
    apply (Nat.div_lt_iff_lt_mul hpk).2; rw [← h52]; exact hf1
  have hN := roundExact_mul_pow s (2 ^ (52 - k) + f / 2 ^ k + c) 0 k
  rw [show (0 : Int) - (k : Int) = -(k : Int) by omega] at hN
  rw [← hN]
  have hNv : (2 ^ (52 - k) + f / 2 ^ k + c) * 2 ^ k = 2 ^ 52 + (f / 2 ^ k * 2 ^ k + c * 2 ^ k) := by
    rw [Nat.add_mul, Nat.add_mul, ← h52]; omega
  rw [hNv]
  have hsum : f / 2 ^ k * 2 ^ k + c * 2 ^ k ≤ 2 ^ 52 := by
    have : (f / 2 ^ k + c) * 2 ^ k ≤ 2 ^ (52 - k) * 2 ^ k :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, ← h52] at this; exact this
  by_cases hcarry : f / 2 ^ k * 2 ^ k + c * 2 ^ k = 2 ^ 52
  · -- the next power of two, `2^53 · 2^-k`
    have hn := roundExact_normal s (N := 2 ^ 52 + 2 ^ 52) (P := 53) (-(k : Int)) (by omega)
      (by omega) (by omega) (by omega)
    rw [hcarry]
    refine hn.trans ?_
    have hsr : shiftRightRNE (2 ^ 52 + 2 ^ 52) (53 - 52) = 2 ^ 52 := by decide +kernel
    simp only [hsr]
    refine (ite_eq_right (by omega)).trans ?_
    apply congrArg (BitVec.ofNat 64)
    rw [← hsb]
    have : (-(k : Int) + (53 : Nat) + 1022).toNat = E := by omega
    rw [this]
    clear hS hf hN hNv hX hq h52 h53 h63 hn hsr
    omega
  · rw [roundExact_normal s (N := 2 ^ 52 + (f / 2 ^ k * 2 ^ k + c * 2 ^ k)) (P := 52)
      (-(k : Int)) (by omega) (by omega) (by omega) (by omega)]
    rw [Nat.sub_self, shiftRightRNE_zero]
    refine (ite_eq_right (by omega)).trans ?_
    apply congrArg (BitVec.ofNat 64)
    rw [← hsb]
    have : (-(k : Int) + (52 : Nat) + 1022).toNat = E - 1 := by omega
    rw [this]
    clear hS hf hN hNv hX hq h52 h53 h63
    have : (E - 1) * 2 ^ 52 + 2 ^ 52 = E * 2 ^ 52 := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega

/-- Adding `d < 2^k` before clearing the low `k` bits adds a unit exactly when the low
bits and `d` carry: `(X + d) / 2^k · 2^k = X / 2^k · 2^k + [X mod 2^k + d ≥ 2^k] · 2^k`. -/
theorem add_clear (X d k : Nat) (hd : d < 2 ^ k) :
    (X + d) / 2 ^ k * 2 ^ k =
      X / 2 ^ k * 2 ^ k + (if 2 ^ k ≤ X % 2 ^ k + d then 1 else 0) * 2 ^ k := by
  have hpk := Nat.two_pow_pos k
  have hm := Nat.mod_lt X hpk
  have hX := Nat.div_add_mod X (2 ^ k)
  have : X + d = (X % 2 ^ k + d) + 2 ^ k * (X / 2 ^ k) := by omega
  rw [this, Nat.add_mul_div_left _ _ hpk, Nat.add_mul, Nat.add_comm]
  congr 1
  by_cases h : 2 ^ k ≤ X % 2 ^ k + d
  · have h1 : (X % 2 ^ k + d) / 2 ^ k = 1 := by apply Nat.div_eq_of_lt_le <;> omega
    rw [ite_eq_left h, h1]
  · rw [ite_eq_right h, Nat.div_eq_of_lt (by omega)]

/-! ## `|x| < 1`: `±1` or `±0` -/

set_option exponentiation.threshold 1100 in
/-- The model on `|x| < 1` (`E ≤ 1022`): the magnitude is `0 + m / d`, `m` the significand
and `d = 2^(1075 - E)` (`2^1074` for subnormals and zeros). -/
theorem roundToIntegral_small (dir : RoundDir) (x : BitVec 64)
    (hE : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1022) :
    roundToIntegral dir x =
      let m := if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52
      let d := 2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)
      if roundUp dir (sign x) 0 m d then roundExact (sign x) 1 0 else zeroBits (sign x) := by
  have hf := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide)
  unfold roundToIntegral
  by_cases hz : x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · by_cases hf0 : x.toNat % 2 ^ 52 = 0
    · have hd : decode x = .zero (sign x) := by
        unfold decode biasedExp fraction; simp only; rw [ite_eq_right (by omega), ite_eq_left hz, ite_eq_left hf0]
      rw [hd]; simp only [hz, hf0, ite_true]
      cases dir <;> simp [roundUp]
    · have hd : decode x = .finite (sign x) (x.toNat % 2 ^ 52) (-1074) := by
        unfold decode biasedExp fraction; simp only; rw [ite_eq_right (by omega), ite_eq_left hz, ite_eq_right hf0]
      rw [hd]; simp only [hz, ite_true]
      rw [ite_eq_right (by omega), show (-(-1074 : Int)).toNat = 1074 by rfl]
      have hlt : x.toNat % 2 ^ 52 < 2 ^ 1074 :=
        Nat.lt_of_lt_of_le hf (Nat.pow_le_pow_right (by decide) (by decide))
      rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.zero_add]
      split <;> simp_all [roundExact]
  · rw [decode_normal x (by omega) (by omega)]
    simp only [hz, ite_false]
    rw [ite_eq_right (by omega), show (-((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) - 1075 : Int)).toNat =
      1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega]
    have hlt : 2 ^ 52 + x.toNat % 2 ^ 52 < 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) :=
      Nat.lt_of_lt_of_le (by omega : 2 ^ 52 + x.toNat % 2 ^ 52 < 2 ^ 53)
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, Nat.zero_add]
    split <;> simp_all [roundExact]

/-- `±1`. -/
theorem roundExact_one (s : Bool) :
    roundExact s 1 0 = if s then 0xbff0000000000000#64 else 0x3ff0000000000000#64 := by
  cases s <;> decide

/-! ## The three ranges through `keepNaN` -/

/-- `1 ≤ |x| < 2^52`: the spec's result, given the unit count `c` the direction adds. -/
theorem keepNaN_general (dir : RoundDir) (x : BitVec 64)
    (hE1 : 1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11) (hE2 : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1074)
    (c : Nat) (hc : c ≤ 1)
    (hup : (if roundUp dir (sign x)
              ((2 ^ 52 + x.toNat % 2 ^ 52) / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11))
              (x.toNat % 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11))
              (2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) then 1 else 0) = c) :
    keepNaN (roundToIntegral dir) x =
      BitVec.ofNat 64 (x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) *
          2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) +
        c * 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) := by
  unfold keepNaN
  rw [ite_eq_right (by rw [isNaN_of_le x (by omega)]; simp), roundToIntegral_general dir x hE1 hE2,
    r_eq _ _ (by omega), hup]
  exact roundExact_general x hE1 hE2 c hc

/-- `|x| < 1`: the spec's result is `±1` if the direction rounds the magnitude up, else
`±0`. -/
theorem keepNaN_small (dir : RoundDir) (x : BitVec 64) (hE : x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 1022) :
    keepNaN (roundToIntegral dir) x =
      let m := if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52
      let d := 2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)
      if roundUp dir (sign x) 0 m d then roundExact (sign x) 1 0 else zeroBits (sign x) := by
  unfold keepNaN
  rw [ite_eq_right (by rw [isNaN_of_le x (by omega)]; simp), roundToIntegral_small dir x hE]

/-- `x &&& 2^63` is `±0` with the sign of `x`. -/
theorem and_sign (x : BitVec 64) : x &&& 0x8000000000000000#64 = zeroBits (sign x) := by
  apply BitVec.eq_of_toNat_eq
  unfold zeroBits
  rw [BitVec.toNat_ofNat, signBit_sign, BitVec.and_comm,
    show (0x8000000000000000#64) = 0xfffffffffffffffe#64 <<< 62 by decide, and_mask 62 (by omega)]
  have := x.isLt
  omega

/-- `±1` from the sign of `x`, as the bytecode builds it: `(x &&& 2^63) ||| 1.0`. -/
theorem sign_or_one (x : BitVec 64) :
    (x &&& 0x8000000000000000#64) ||| 0x3ff0000000000000#64 = roundExact (sign x) 1 0 := by
  rw [and_sign, roundExact_one]
  cases sign x <;> decide

end Builtins.Float
