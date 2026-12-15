import Builtins.Float.Adddf3.Impl
import Builtins.Float.Adddf3.Jam
import Builtins.Float.Divdf3.Pack

/-!
# `__adddf3`, layer 2: rounding and packing (proved)

`roundPack_eq`: the transcription's `roundPack sign X T` (from the overflow test to the
end of `src/float/adddf3.rs`) is the model's `roundExact s T (XI - 1078)`, for a
significand `T ∈ [2^55, 2^56)` (implicit bit at 55, 3 guard bits), the sign bit of `s`,
and an exponent register `X` holding the signed value `XI ∈ [-62, 2047]`.

* `pack_eq`: the packing with the round-to-nearest-even increment on the 3 low bits is
  the exponent field and the fraction plus `shiftRightRNE T' 3 - T' / 8`.
* `XI ≥ 2047`: `∞` (`roundExact_normal`: the exponent field reaches `2047`).
* `1 ≤ XI ≤ 2046`: `roundExact_normal` with the leading bit `P = 55`: the field
  `(XI - 1)·2^52` plus the rounded significand (a carry rolls into the exponent, up to
  `∞` at `XI = 2046`).
* `XI ≤ 0`: the shift by `1 - XI ∈ [1, 63]` with a sticky bit is `jam T (1 - XI)`, and
  rounding that by 3 bits is rounding `T` by `4 - XI` bits (`shiftRightRNE_jam`), the
  model's subnormal rounding (`Divdf3.roundExact_subnormal`).
-/

namespace Builtins.Float.Adddf3

open Ieee754.Binary64

theorem toNat_and_seven (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and, show (7#64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The packing: fields, then the round-to-nearest-even increment of the 3 low bits. -/
theorem pack_eq (s : Bool) (X T : BitVec 64) (hX : X.toNat ≤ 2046) :
    pack (BitVec.ofNat 64 (Ieee754.Binary64.signBit s)) X T =
      BitVec.ofNat 64 (Ieee754.Binary64.signBit s + (X.toNat * 2 ^ 52 + T.toNat / 8 % 2 ^ 52) +
        (shiftRightRNE T.toNat 3 - T.toNat / 8)) := by
  have hlow : (T >>> 3 &&& sigMask).toNat = T.toNat / 8 % 2 ^ 52 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show sigMask.toNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hexp : (X <<< 52).toNat = X.toNat * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    simp only [Nat.reducePow] at hX ⊢; omega
  have hm : T.toNat / 8 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hF : (T >>> 3 &&& sigMask) ||| X <<< 52 =
      BitVec.ofNat 64 (X.toNat * 2 ^ 52 + T.toNat / 8 % 2 ^ 52) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : X.toNat * 2 ^ 52 + T.toNat / 8 % 2 ^ 52 < 2 ^ 64 := by
      simp only [Nat.reducePow] at hX hm ⊢; omega
    rw [BitVec.toNat_or, hlow, hexp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.or_comm,
      Nat.mul_comm (X.toNat), ← Nat.two_pow_add_eq_or_of_lt hm, Nat.mul_comm]
  have hF2 : X.toNat * 2 ^ 52 + T.toNat / 8 % 2 ^ 52 < 2 ^ 63 := by
    simp only [Nat.reducePow] at hX hm ⊢; omega
  unfold pack
  simp only
  rw [hF, Divdf3.ofNat_or_signBit s hF2, shiftRightRNE_eq_add _ (by decide : 0 < 3)]
  rw [show 2 ^ 3 = 8 from rfl, show 2 ^ (3 - 1) = 4 from rfl]
  have hsb : Ieee754.Binary64.signBit s % 2 = 0 ∧ Ieee754.Binary64.signBit s ≤ 2 ^ 63 := by
    unfold Ieee754.Binary64.signBit; split <;> simp
  have hpar : (Ieee754.Binary64.signBit s + (X.toNat * 2 ^ 52 + T.toNat / 8 % 2 ^ 52)) % 2 =
      T.toNat / 8 % 2 := by
    simp only [Nat.reducePow] at hsb ⊢; omega
  have hF3 : X.toNat * 2 ^ 52 + T.toNat / 8 % 2 ^ 52 < 2047 * 2 ^ 52 := by
    simp only [Nat.reducePow] at hX hm ⊢; omega
  generalize X.toNat * 2 ^ 52 + T.toNat / 8 % 2 ^ 52 = F at hF2 hF3 hpar
  have h7 := toNat_and_seven T
  have hr8 := Nat.mod_lt T.toNat (show 0 < 8 by decide)
  have hbig : Ieee754.Binary64.signBit s + F + 1 < 2 ^ 64 := by
    simp only [Nat.reducePow] at hsb hF3 ⊢; omega
  have hlt4 : (4#64 < T &&& 7#64) ↔ 4 < T.toNat % 8 := by rw [BitVec.lt_def, h7]; rfl
  have heq4 : (T &&& 7#64 = 4#64) ↔ T.toNat % 8 = 4 := by rw [← BitVec.toNat_inj, h7]; rfl
  have hodd : (BitVec.ofNat 64 (Ieee754.Binary64.signBit s + F) &&& 1#64) =
      BitVec.ofNat 64 (T.toNat / 8 % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show Ieee754.Binary64.signBit s + F < 2 ^ 64 by omega), hpar,
      Nat.mod_eq_of_lt (show T.toNat / 8 % 2 < 2 ^ 64 by omega)]
  have hadd : ∀ c, c ≤ 1 → BitVec.ofNat 64 (Ieee754.Binary64.signBit s + F) + BitVec.ofNat 64 c =
      BitVec.ofNat 64 (Ieee754.Binary64.signBit s + F + c) := by
    intro c hc
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show _ < 2 ^ 64 by omega)]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  by_cases c1 : 4 < T.toNat % 8
  · rw [ite_eq_left (hlt4.2 c1), ite_eq_left (by omega), show (1#64) = BitVec.ofNat 64 1 from rfl,
      hadd 1 (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  · rw [ite_eq_right (mt hlt4.1 c1)]
    by_cases c2 : T.toNat % 8 = 4
    · rw [ite_eq_left (heq4.2 c2), hodd, hadd _ (by omega)]
      apply congrArg (BitVec.ofNat 64)
      by_cases c3 : T.toNat / 8 % 2 = 1
      · rw [ite_eq_left (by omega)]; omega
      · rw [ite_eq_right (by omega)]; omega
    · rw [ite_eq_right (mt heq4.1 c2), ite_eq_right (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)

/-- `(2046).slt X`: the exponent is at least `2047`. -/
theorem slt_2046 {X : BitVec 64} {XI : Int} (hX : X.toInt = XI) :
    (2046#64).slt X = decide (2046 < XI) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, hX, decide_eq_true_iff]
  rw [show (2046#64).toInt = 2046 from rfl]

/-- `X.slt 1`: the exponent is at most `0`. -/
theorem slt_one {X : BitVec 64} {XI : Int} (hX : X.toInt = XI) :
    X.slt 1#64 = decide (XI < 1) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, hX, decide_eq_true_iff]
  rw [show (1#64).toInt = 1 from rfl]

/-- The sticky test of a right shift by `sh ∈ [1, 63]`: `x << (64 - sh) ≠ 0` iff the
dropped bits are not all zero. -/
theorem shl_ne_zero_iff (x : BitVec 64) {sh : Nat} (h1 : 1 ≤ sh) (h2 : sh ≤ 63) :
    x <<< (64 - sh) ≠ 0#64 ↔ x.toNat % 2 ^ sh ≠ 0 := by
  have hp : 2 ^ 64 = 2 ^ sh * 2 ^ (64 - sh) := by rw [← Nat.pow_add]; congr 1; omega
  rw [ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hp,
    Nat.mul_mod_mul_right, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_eq_zero]
  have := Nat.two_pow_pos (64 - sh)
  constructor
  · intro h h'; exact h (Or.inl h')
  · rintro h (h' | h'); exact h h'; omega

/-- The shift into the subnormal range with its sticky bit is `jam`. -/
theorem jam_toNat (x : BitVec 64) {sh : Nat} (h1 : 1 ≤ sh) (h2 : sh ≤ 63) :
    ((x >>> sh) ||| (if x <<< (64 - sh) ≠ 0#64 then 1#64 else 0#64)).toNat =
      jam x.toNat sh := by
  unfold jam stk
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases h : x.toNat % 2 ^ sh = 0
  · rw [ite_eq_right (fun h' => (shl_ne_zero_iff x h1 h2).1 h' h), ite_eq_left h]; rfl
  · rw [ite_eq_left ((shl_ne_zero_iff x h1 h2).2 h), ite_eq_right h]; rfl

theorem jam_lt {x sh : Nat} (hx : x < 2 ^ 56) (h1 : 1 ≤ sh) : jam x sh < 2 ^ 55 := by
  rw [jam_eq]
  have := stk_le (x % 2 ^ (sh + 1))
  have : x / 2 ^ (sh + 1) ≤ x / 2 ^ 2 :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
  simp only [Nat.reducePow] at *
  omega

/-- **Rounding and packing.** `roundPack` is the model's rounding of `T ∈ [2^55, 2^56)`
at exponent `XI - 1078`, for `X` holding `XI ∈ [-62, 2047]`. -/
theorem roundPack_eq (s : Bool) {X : BitVec 64} {XI : Int} (hX : X.toInt = XI)
    (h1 : -62 ≤ XI) (h2 : XI ≤ 2047) (T : BitVec 64) (hT1 : 2 ^ 55 ≤ T.toNat)
    (hT2 : T.toNat < 2 ^ 56) :
    roundPack (BitVec.ofNat 64 (Ieee754.Binary64.signBit s)) X T =
      roundExact s T.toNat (XI - 1078) := by
  have hn := Divdf3.toNat_of_toInt hX
  have hl := X.isLt
  have hsb : Ieee754.Binary64.signBit s ≤ 2 ^ 63 := by
    unfold Ieee754.Binary64.signBit; split <;> simp
  unfold roundPack
  rw [slt_2046 hX, slt_one hX]
  by_cases hinf : 2046 < XI
  · rw [decide_eq_true hinf, ite_eq_left rfl,
      roundExact_normal s (P := 55) (XI - 1078) (by omega) hT1 hT2 (by omega)]
    have hr := shiftRightRNE_normal_bounds (P := 55) (by omega) hT1 hT2
    rw [ite_eq_left (by simp only [Nat.reducePow] at hr ⊢; omega), BitVec.or_comm]
    exact Divdf3.signBit_or_infRep s
  rw [decide_eq_false hinf, ite_eq_right (by simp)]
  by_cases hsub : XI < 1
  · rw [decide_eq_true hsub, ite_eq_left rfl]
    simp only
    have hsh : (1#64 - X).toNat = (1 - XI).toNat := by
      rw [BitVec.toNat_sub, show (1#64).toNat = 1 from rfl]
      simp only [Nat.reducePow] at hn hl ⊢; omega
    have hsh2 : (64#64 - (1#64 - X)).toNat = 64 - (1 - XI).toNat := by
      rw [BitVec.toNat_sub, hsh, show (64#64).toNat = 64 from rfl]; omega
    rw [hsh, hsh2, Nat.mod_eq_of_lt (show (1 - XI).toNat < 64 by omega),
      Nat.mod_eq_of_lt (show 64 - (1 - XI).toNat < 64 by omega)]
    have hj := jam_toNat T (sh := (1 - XI).toNat) (by omega) (by omega)
    generalize (T >>> (1 - XI).toNat ||| if T <<< (64 - (1 - XI).toNat) ≠ 0#64 then 1#64 else 0#64)
      = T' at hj
    have hjl := jam_lt hT2 (sh := (1 - XI).toNat) (by omega)
    rw [pack_eq s 0 T' (by decide), Divdf3.roundExact_subnormal s hT1 hT2 (by omega), hj,
      shiftRightRNE_jam _ _ (by omega : 2 ≤ 3),
      show (1 - XI).toNat + 3 = (4 - XI).toNat by omega]
    apply congrArg (BitVec.ofNat 64)
    have := shiftRightRNE_ge (jam T.toNat (1 - XI).toNat) 3
    rw [shiftRightRNE_jam _ _ (by omega : 2 ≤ 3),
      show (1 - XI).toNat + 3 = (4 - XI).toNat by omega] at this
    simp only [Nat.reducePow, show (0 : BitVec 64).toNat = 0 from rfl] at hjl this ⊢
    omega
  · rw [decide_eq_false hsub, ite_eq_right (by simp)]
    have hXn : X.toNat = XI.toNat := by omega
    rw [pack_eq s X T (by omega),
      roundExact_normal s (P := 55) (XI - 1078) (by omega) hT1 hT2 (by omega),
      show (XI - 1078 + ((55 : Nat) : Int) + 1022).toNat = (XI - 1).toNat by omega,
      show 55 - 52 = 3 from rfl]
    have hr := shiftRightRNE_normal_bounds (P := 55) (by omega) hT1 hT2
    have hge := shiftRightRNE_ge T.toNat 3
    rw [show 55 - 52 = 3 from rfl] at hr
    have hd : T.toNat / 8 % 2 ^ 52 = T.toNat / 8 - 2 ^ 52 := by
      simp only [Nat.reducePow] at hT1 hT2 ⊢; omega
    rw [hXn, hd]
    by_cases hc : 2047 * 2 ^ 52 ≤ (XI - 1).toNat * 2 ^ 52 + shiftRightRNE T.toNat 3
    · rw [ite_eq_left hc]
      unfold infBits
      apply congrArg (BitVec.ofNat 64)
      simp only [Nat.reducePow] at hr hc hge hT1 hT2 ⊢; omega
    · rw [ite_eq_right hc]
      apply congrArg (BitVec.ofNat 64)
      simp only [Nat.reducePow] at hr hc hge hT1 hT2 ⊢; omega

end Builtins.Float.Adddf3
