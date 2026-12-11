import Builtins.Float.Fmaf.Main
import Builtins.Float.Extendsfdf2Math
import Builtins.Float.CmpSf
import Ieee754.Binary32.Fma

/-!
# `fmaf`, layer 2: the operands' fields

The bytecode reads an `f32` operand's fields from its register with masks and shifts; here
they are the binary32 fields of `f32Arg a` (its low half), with `fmafMag a`, the magnitude
`(f32Arg a).toNat % 2^31`, standing for the exponent and fraction together:

* the exponent field `(a >> 23) & 0xff` is `fmafMag a / 2^23`, the fraction `a & 0x7fffff`
  is `fmafMag a % 2^23`, `a & 0x7fffffff` is `fmafMag a`;
* the sign bits `(b ^ a) & 2^31` and `c & 2^31` are `sgBits` of the signs, `c << 32 >> 32`
  is `f32Arg c` zero-extended;
* `fmafSig`, `fmafExp`: the unpacked significand and exponent (`(f + 2^23, E)` or `(f, 1)`);
* `fmaf_rx_not_nan`: a rounding is never NaN.
-/

namespace Builtins.Float.Fmaf

open Ieee754
open Ieee754.Binary64 (signed roundMant)

/-- The magnitude of the `f32` in the low half of `a`: its exponent and fraction fields. -/
def fmafMag (a : BitVec 64) : Nat := (f32Arg a).toNat % 2 ^ 31

theorem fmafMag_lt (a : BitVec 64) : fmafMag a < 2 ^ 31 := Nat.mod_lt _ (by decide)

theorem fmaf_abs_toNat (a : BitVec 64) : (a &&& 0x7fffffff#64).toNat = fmafMag a :=
  toNat_and_abs32 a

theorem fmaf_exp_toNat (a : BitVec 64) : (a >>> 23 &&& 0xff#64).toNat = fmafMag a / 2 ^ 23 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (0xff#64).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  unfold fmafMag
  rw [toNat_f32Arg]
  omega

theorem fmaf_frac_toNat (a : BitVec 64) : (a &&& 0x7fffff#64).toNat = fmafMag a % 2 ^ 23 := by
  rw [BitVec.toNat_and, show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold fmafMag
  rw [toNat_f32Arg]
  omega

theorem fmaf_sign_and (a : BitVec 64) :
    a &&& 0x80000000#64 = sgBits (Binary32.sign (f32Arg a)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x80000000#64).toNat = 2 ^ 31 from rfl, and_two_pow_eq,
    sgBits_toNat]
  unfold Binary32.sign Binary32.signBit
  rw [toNat_f32Arg]
  by_cases h : 2 ^ 31 ≤ a.toNat % 2 ^ 32
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

theorem sgBits_xor (s t : Bool) : sgBits s ^^^ sgBits t = sgBits (s ^^ t) := by
  cases s <;> cases t <;> decide

theorem sgBits_and (s t : Bool) : sgBits s &&& sgBits t = sgBits (s && t) := by
  cases s <;> cases t <;> decide

theorem fmaf_sign_xor (a b : BitVec 64) :
    (b ^^^ a) &&& 0x80000000#64 =
      sgBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) := by
  have h : (b ^^^ a) &&& 0x80000000#64 = (a &&& 0x80000000#64) ^^^ (b &&& 0x80000000#64) := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_xor]
    cases a[i] <;> cases b[i] <;> simp
  rw [h, fmaf_sign_and, fmaf_sign_and, sgBits_xor]

theorem fmaf_zext (c : BitVec 64) : c <<< 32 >>> 32 = (f32Arg c).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_shl32, setWidth32_toNat, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (by decide)]

/-- The unpacked significand of an operand with exponent field `E < 255`. -/
theorem fmaf_sig_toNat (a E : BitVec 64) (hE : E.toNat = fmafMag a / 2 ^ 23) (h255 : E.toNat < 255) :
    fmafSig a E = BitVec.ofNat 64
      (if fmafMag a / 2 ^ 23 = 0 then fmafMag a % 2 ^ 23 else 2 ^ 23 + fmafMag a % 2 ^ 23) := by
  apply BitVec.eq_of_toNat_eq
  unfold fmafSig
  have ht : ((E + 0xff#64) >>> 8).toNat = if fmafMag a / 2 ^ 23 = 0 then 0 else 1 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    split <;> omega
  have hF := fmaf_frac_toNat a
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, ht, hF, BitVec.toNat_ofNat]
  have hf : fmafMag a % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  split
  · simp; omega
  · rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (by decide),
      Nat.mod_eq_of_lt (show 2 ^ 23 + fmafMag a % 2 ^ 23 < 2 ^ 64 by omega), Nat.or_comm,
      Nat.or_two_pow_eq_add_of_lt hf, Nat.add_comm]

/-- The unpacked exponent: `E`, or `1` for `E = 0`. -/
theorem fmaf_exp_val (E : BitVec 64) (h255 : E.toNat < 255) :
    fmafExp E = BitVec.ofNat 64 (if E.toNat = 0 then 1 else E.toNat) := by
  apply BitVec.eq_of_toNat_eq
  unfold fmafExp
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat]
  split <;> omega

/-! ## A rounding is never NaN -/

theorem fmaf_pack_mag (s : Bool) (mant : Nat) (q : Int) (h : mant < 2 ^ 24) :
    (Binary32.pack s mant q).toNat % 2 ^ 31 ≤ 0x7f800000 := by
  have hs := signBit32_le s
  have hsb : Binary32.signBit s = 0 ∨ Binary32.signBit s = 2 ^ 31 := by
    cases s <;> simp [Binary32.signBit]
  unfold Binary32.pack
  split
  · rw [BitVec.toNat_ofNat]; omega
  · simp only
    split
    · unfold Binary32.infBits; rw [BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_ofNat]; omega

theorem fmaf_roundMant_le (m : Nat) (e : Int) (hm : m ≠ 0) :
    roundMant m e (Binary32.quantum ((Nat.log2 m : Int) + e)) ≤ 2 ^ 24 := by
  obtain ⟨h1, h2⟩ := Binary64.log2_bounds hm
  generalize hL : Nat.log2 m = L at h1 h2
  have hq : (L : Int) + e - 23 ≤ Binary32.quantum ((L : Int) + e) := by
    unfold Binary32.quantum; omega
  generalize Binary32.quantum ((L : Int) + e) = q at hq
  unfold roundMant
  split
  · -- exact: `m·2^(e - q)`, `e - q ≤ 23 - L`
    have hj : (e - q).toNat + L ≤ 23 := by omega
    calc m * 2 ^ (e - q).toNat ≤ (2 ^ (L + 1) - 1) * 2 ^ (e - q).toNat :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ (L + 1) * 2 ^ (e - q).toNat := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (L + 1 + (e - q).toNat) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  · have := Binary64.shiftRightRNE_le m (q - e).toNat
    have : m / 2 ^ (q - e).toNat < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    omega

theorem fmaf_rx_mag (s : Bool) (m : Nat) (e : Int) :
    (Binary32.roundExact s m e).toNat % 2 ^ 31 ≤ 0x7f800000 := by
  rw [fmaf_rx_eq_roundMant]
  split
  · unfold Binary32.zeroBits; rw [BitVec.toNat_ofNat]
    cases s <;> simp [Binary32.signBit]
  · rename_i hm
    have hle := fmaf_roundMant_le m e hm
    split
    · exact fmaf_pack_mag _ _ _ (by decide)
    · exact fmaf_pack_mag _ _ _ (by omega)

theorem fmaf_not_nan_of_mag (x : Binary32.Bits) (h : x.toNat % 2 ^ 31 ≤ 0x7f800000) :
    Binary32.isNaN x = false := by
  unfold Binary32.isNaN
  by_cases h1 : x.toNat % 2 ^ 31 = 0x7f800000
  · rw [decodeSf_inf x h1]; rfl
  · by_cases h2 : x.toNat % 2 ^ 31 = 0
    · rw [decodeSf_zero x h2]; rfl
    · by_cases h3 : x.toNat % 2 ^ 31 < 2 ^ 23
      · rw [decodeSf_sub x (by omega) h3]; rfl
      · rw [decodeSf_normal x (by omega) (by omega)]; rfl

theorem fmaf_rx_not_nan (s : Bool) (m : Nat) (e : Int) :
    Binary32.isNaN (Binary32.roundExact s m e) = false :=
  fmaf_not_nan_of_mag _ (fmaf_rx_mag s m e)

end Builtins.Float.Fmaf
