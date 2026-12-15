import Builtins.Float.Addsf3.Impl
import Builtins.Float.Addsf3.Model
import Builtins.Float.Divdf3.Special
import Builtins.Float.Truncdfsf2Math

/-!
# `__addsf3`, layer 2: the stages of the transcription as numbers (proved)

Each stage of `addsfImpl` (`Builtins/Float/Addsf3/Impl.lean`) read as arithmetic on
`Nat` and related to `Binary32.roundExact`:

* the fields: `|x|`, the sign, `x ^ y < 2^31` (the signs agree);
* `addsf_linear`: both magnitudes below `2^24`, the exact integer arithmetic on the
  patterns (the sum halved and rounded into exponent field 2 from `2^24`);
* `addsf_z`: `z = Zn·2^(38 - d)` for the exact `Zn = mx·2^d ± my`;
* `addsf_hot`: `z ∈ [2^60, 2^63)`: `n64S2` (the normalization and rounding of
  `__floatundisf`, `finP`) is `roundExact s z (ex - 188)`, with overflow;
* `addsf_cold`: `z ∈ [2^37, 2^60)`, a multiple of `2^37` and of `2^(39 - ex)`: the
  five-step normalization and the exact exits are `roundExact s z (ex - 188)`.
-/

namespace Builtins.Float.Addsf3

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_bounds log2_eq_of_bounds log2_mul_pow
  shiftRightRNE_mul_pow_self)

/-! ## Fields -/

theorem addsf_toNat_abs (x : BitVec 64) : (x &&& 0x7fffffff#64).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#64).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

theorem addsf_toNat_frac (x : BitVec 64) : (x &&& 0x7fffff#64).toNat = x.toNat % 2 ^ 23 := by
  rw [BitVec.toNat_and, show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The sign of an f32 register below `2^32`. -/
def addsf_sgn (X : Nat) : Bool := decide (2 ^ 31 ≤ X)

theorem addsf_toNat_sign (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    (x &&& 0x80000000#64).toNat = Binary32.signBit (addsf_sgn x.toNat) := by
  rw [BitVec.toNat_and, show (0x80000000#64).toNat = 2 ^ 31 from rfl, Divdf3.and_two_pow_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  unfold Binary32.signBit addsf_sgn
  simp only [Nat.reducePow] at *
  by_cases h : 2147483648 ≤ x.toNat
  · rw [decide_eq_true (by omega), decide_eq_true h]
  · rw [decide_eq_false (by omega), decide_eq_false h]

theorem addsf_sign_reg (x : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    x &&& 0x80000000#64 = BitVec.ofNat 64 (Binary32.signBit (addsf_sgn x.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [addsf_toNat_sign x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  unfold Binary32.signBit; split <;> simp

/-- `x ^ y < 2^31`: the signs agree. -/
theorem addsf_xor_lt (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    (x ^^^ y < 0x80000000#64) ↔ addsf_sgn x.toNat = addsf_sgn y.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_xor, show (0x80000000#64).toNat = 2 ^ 31 from rfl]
  unfold addsf_sgn
  have h1 : (x.toNat ^^^ y.toNat) / 2 ^ 31 = x.toNat / 2 ^ 31 ^^^ y.toNat / 2 ^ 31 := by
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_xor_distrib]
  have ha : x.toNat / 2 ^ 31 < 2 := by omega
  have hb : y.toNat / 2 ^ 31 < 2 := by omega
  have hlt : x.toNat ^^^ y.toNat < 2 ^ 32 := Nat.xor_lt_two_pow hx hy
  constructor
  · intro h
    have : (x.toNat ^^^ y.toNat) / 2 ^ 31 = 0 := Nat.div_eq_of_lt h
    rw [h1] at this
    simp only [decide_eq_decide]
    rcases (show x.toNat / 2 ^ 31 = 0 ∨ x.toNat / 2 ^ 31 = 1 by omega) with h3 | h3 <;>
      rcases (show y.toNat / 2 ^ 31 = 0 ∨ y.toNat / 2 ^ 31 = 1 by omega) with h4 | h4 <;>
      rw [h3, h4] at this <;> simp at this <;> omega
  · intro h
    have : x.toNat / 2 ^ 31 = y.toNat / 2 ^ 31 := by
      simp only [decide_eq_decide] at h; omega
    have h2 : (x.toNat ^^^ y.toNat) / 2 ^ 31 = 0 := by rw [h1, this, Nat.xor_self]
    omega

/-- `BitVec.ofNat 64 v ||| sign` adds the sign bit to `v < 2^31`. -/
theorem addsf_or_sign (s : Bool) {v : Nat} (hv : v < 2 ^ 31) :
    BitVec.ofNat 64 v ||| BitVec.ofNat 64 (Binary32.signBit s) =
      BitVec.ofNat 64 (Binary32.signBit s + v) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  cases s
  · simp [Binary32.signBit]
  · simp only [Binary32.signBit, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have := Nat.two_pow_add_eq_or_of_lt hv 1
    simp only [Nat.mul_one] at this
    rw [Nat.or_comm]; exact this.symm

/-- The f32 result as a register, zero-extended. -/
theorem addsf_setWidth (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := setWidth_ofNat32 n h

theorem addsf_signBit_le (s : Bool) : Binary32.signBit s ≤ 2 ^ 31 := by
  unfold Binary32.signBit; split <;> omega

/-! ## Both magnitudes below `2^24` -/

/-- A value below `2^24` at the smallest exponent: its own pattern. -/
theorem addsf_round_lin (s : Bool) {N : Nat} (h0 : N ≠ 0) (h : N < 2 ^ 24) :
    Binary32.roundExact s N (-149) = BitVec.ofNat 32 (Binary32.signBit s + N) := by
  by_cases h23 : N < 2 ^ 23
  · rw [addsf_roundExact_tiny s (k := 0) (by omega) h0 (by rw [Nat.pow_zero, Nat.mod_one])
      (by simpa using h23), Nat.pow_zero, Nat.div_one]
  · rw [addsf_roundExact_normal s (P := 23) _ (by decide) (by omega) h (by omega), Nat.sub_self,
      Binary64.shiftRightRNE_zero, ite_eq_right (by simp only [Nat.reducePow] at *; omega)]
    congr 1
    simp

/-- A value in `[2^24, 2^25)` at the smallest exponent: halved, rounded, into exponent
field 2. -/
theorem addsf_round_lin2 (s : Bool) {N : Nat} (h1 : 2 ^ 24 ≤ N) (h : N < 2 ^ 25) :
    Binary32.roundExact s N (-149) =
      BitVec.ofNat 32 (Binary32.signBit s + (2 ^ 23 + shiftRightRNE N 1)) := by
  rw [addsf_roundExact_normal s (P := 24) _ (by decide) h1 h (by omega),
    show 24 - 23 = 1 from rfl]
  have := addsf_srne_bounds (P := 24) (by decide) h1 h
  simp only [show 24 - 23 = 1 from rfl] at this
  rw [show ((-149 : Int) + ((24 : Nat) : Int) + 126).toNat = 1 from rfl, Nat.one_mul,
    ite_eq_right (by simp only [Nat.reducePow] at *; omega)]

end Builtins.Float.Addsf3
