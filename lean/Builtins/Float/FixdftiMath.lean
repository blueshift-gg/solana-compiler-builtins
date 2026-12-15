import Ieee754.Binary64.Int128Conv
import Builtins.Float.FixunsdftiMath
import Builtins.Float.FixdfdiMath

/-!
# `__fixdfti`: the transcription meets the model

`fixdftiLo`/`fixdftiHi` transcribe the two result halves of `__fixdfti`'s bytecode
(`Builtins/Float/Fixdfti.lean`, Rust `src/float/fixdfti.rs`) in `BitVec 64`: unsigned
comparisons of `a = x << 1` (`|x|`'s bits, doubled), `__fixdfdi`'s shift on `[1, 2^64)`
negated by the sign mask (`(r ^ s) - s`, high half `s`), on `[2^64, 2^127)` the halves of
`±m · 2^(E - 1085)` with the significand negated first (`fixdfti_two_word`, through
`toi128_shl_sext`: `m` has ten trailing zeros, so negating it negates the product), and the
saturation `i128::MAX ^ s`.

`fixdfti_eq` proves `hi ++ lo = toInt128Sat x` by comparing both with `__fixunsdfti` on
`|x|` (`absBits`): the bytecode is its transcription of `|x|` saturated at `2^127` and
signed (`fixdfti_eq_abs`), and so is the model (`fixdfti_toInt128Sat_eq`), as
`FixdfdiMath.lean` does for `__fixdfdi`.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The significand of `|x|` with the implicit bit on bit 62, negated for a negative `x`
(`(m ^ s) - s`, `s = x s>> 63`): the two-word path of `__fixdfti`. -/
def fixdftiSm (x : BitVec 64) : BitVec 64 :=
  ((x <<< 10 &&& 0x3ffffffffffffc00#64 ||| 0x4000000000000000#64) ^^^ x.sshiftRight 63) -
    x.sshiftRight 63

/-- The low half (`r0`) of `__fixdfti`'s bytecode, transcribed. -/
def fixdftiLo (x : BitVec 64) : BitVec 64 :=
  if x <<< 1 < 0x87e0000000000000#64 then
    if x <<< 1 < 0x7fe0000000000000#64 then 0
    else (((x <<< 11 ||| 0x8000000000000000#64) >>> ((1086#64 - x <<< 1 >>> 53).toNat % 64)) ^^^
      x.sshiftRight 63) - x.sshiftRight 63
  else if x <<< 1 < 0x8fc0000000000000#64 then
    fixdftiSm x <<< 1 <<< ((x <<< 1 >>> 53 + 0xfffffffffffffbc2#64).toNat % 64)
  else if x <<< 1 < 0xffe0000000000001#64 then x.sshiftRight 63 ^^^ -1#64
  else 0

/-- The high half (`r2`) of `__fixdfti`'s bytecode, transcribed. -/
def fixdftiHi (x : BitVec 64) : BitVec 64 :=
  if x <<< 1 < 0x87e0000000000000#64 then
    if x <<< 1 < 0x7fe0000000000000#64 then 0
    else x.sshiftRight 63
  else if x <<< 1 < 0x8fc0000000000000#64 then
    (fixdftiSm x).sshiftRight ((x <<< 1 >>> 53 + 0xfffffffffffffbc2#64 ^^^ 63#64).toNat % 64)
  else if x <<< 1 < 0xffe0000000000001#64 then x.sshiftRight 63 ^^^ 0x7fffffffffffffff#64
  else 0

/-! ## The model through `toNat128Sat` of `|x|` -/

/-- The finite case of `fixdfti_toInt128Sat_eq`, for the truncated magnitude `v`. -/
theorem fixdfti_sat_of_trunc (s : Bool) (v : Nat) :
    (if 2 ^ 127 ≤ v then
        (if s = true then BitVec.ofNat 128 (2 ^ 127) else BitVec.ofNat 128 (2 ^ 127 - 1))
      else if s = true then -BitVec.ofNat 128 v else BitVec.ofNat 128 v) =
    (if 2 ^ 127 ≤ (if 2 ^ 128 ≤ v then BitVec.allOnes 128 else BitVec.ofNat 128 v).toNat then
        (if s = true then BitVec.ofNat 128 (2 ^ 127) else BitVec.ofNat 128 (2 ^ 127 - 1))
      else if s = true then -(if 2 ^ 128 ≤ v then BitVec.allOnes 128 else BitVec.ofNat 128 v)
      else (if 2 ^ 128 ≤ v then BitVec.allOnes 128 else BitVec.ofNat 128 v)) := by
  by_cases hv : 2 ^ 128 ≤ v
  · simp [hv, show 2 ^ 127 ≤ v by omega]
  · have hv' : (BitVec.ofNat 128 v).toNat = v := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hv, ite_false, hv']

/-- Rust's `as i128` is `as u128` of `|x|`, saturated at `2^127` and signed. -/
theorem fixdfti_toInt128Sat_eq (x : BitVec 64) :
    toInt128Sat x =
      if 2 ^ 127 ≤ (toNat128Sat (absBits x)).toNat then
        (if sign x then BitVec.ofNat 128 (2 ^ 127) else BitVec.ofNat 128 (2 ^ 127 - 1))
      else if sign x then -toNat128Sat (absBits x) else toNat128Sat (absBits x) := by
  have hp := absBits_toNat x
  have hx := x.isLt
  have hs : sign (absBits x) = false := by
    unfold sign; rw [hp]; simp only [decide_eq_false_iff_not]; omega
  have hE : biasedExp (absBits x) = biasedExp x := by
    unfold biasedExp; rw [hp]; omega
  have hf : fraction (absBits x) = fraction x := by
    unfold fraction; rw [hp]; omega
  unfold toInt128Sat toNat128Sat decode
  rw [hs, hE, hf]
  generalize sign x = s
  generalize biasedExp x = E
  generalize fraction x = f
  by_cases h1 : E = 2047
  · by_cases h2 : f = 0
    · cases s <;> simp [h1, h2]
    · cases s <;> simp [h1, h2]
  · by_cases h3 : E = 0
    · by_cases h2 : f = 0
      · cases s <;> simp [h2, h3]
      · simp only [h3, h2, ite_false]
        exact fixdfti_sat_of_trunc s _
    · simp only [h1, h3, ite_false, Bool.false_eq_true]
      exact fixdfti_sat_of_trunc s _

/-! ## The bytecode through `__fixunsdfti`'s of `|x|` -/

/-- `(-m)` sign-extended is `-m`, for `0 < m < 2^63`. -/
theorem toi128_signExtend_neg (m : BitVec 64) (h0 : m.toNat ≠ 0) (h : m.toNat < 2 ^ 63) :
    (-m).signExtend 128 = -(m.setWidth 128) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (-m).msb = true := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_neg]; simp only [decide_eq_true_eq]; omega
  rw [BitVec.toNat_signExtend, hm, BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_neg,
    BitVec.toNat_setWidth]
  simp only [ite_true]
  omega

/-- The significand of `|x|` with the implicit bit on bit 62: `m >> 1`, as the source
writes it (LLVM turns it into a mask). -/
theorem fixdfti_m62_eq (x : BitVec 64) :
    x <<< 10 &&& 0x3ffffffffffffc00#64 ||| 0x4000000000000000#64 =
      ((x <<< 11) ||| 0x8000000000000000#64) >>> 1 := by
  have c1 : ∀ i : Fin 64, (0x3ffffffffffffc00#64).getLsbD i = decide (10 ≤ i.val ∧ i.val < 62) := by
    decide
  have c2 : ∀ i : Fin 64, (0x4000000000000000#64).getLsbD i = decide (i.val = 62) := by decide
  have c3 : ∀ i : Fin 64, (0x8000000000000000#64).getLsbD i = decide (i.val = 63) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, c1 ⟨i, hi⟩, c2 ⟨i, hi⟩]
  by_cases h : 1 + i < 64
  · rw [c3 ⟨1 + i, h⟩]
    by_cases h10 : i < 10
    · simp [h10, show 1 + i < 11 by omega]; omega
    · simp [h10, show ¬ 1 + i < 11 by omega, show 1 + i - 11 = i - 10 by omega]
      by_cases h62 : i = 62
      · simp [h62]
      · simp [h62, hi, h, show 10 ≤ i by omega, show i < 62 by omega, show ¬ 1 + i = 63 by omega]
  · have : i = 63 := by omega
    subst this
    simp

/-- The significand of `|x|` with the implicit bit on bit 62, as a number. -/
theorem fixdfti_m62_toNat (x : BitVec 64) :
    (x <<< 10 &&& 0x3ffffffffffffc00#64 ||| 0x4000000000000000#64).toNat =
      (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ 10 := by
  rw [fixdfti_m62_eq, BitVec.toNat_ushiftRight, toi128_m64_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- `(r ^ s) - s` for the all-ones mask `s`: `-r`. -/
theorem toi128_xor_allOnes_sub (r : BitVec 64) :
    (r ^^^ BitVec.allOnes 64) - BitVec.allOnes 64 = -r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.xor_allOnes, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_neg,
    BitVec.toNat_allOnes]
  have := r.isLt
  omega

/-- `(-a) << j = -(a << j)`. -/
theorem toi128_neg_shiftLeft (a : BitVec 128) (j : Nat) : (-a) <<< j = -(a <<< j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow, BitVec.neg_mul]

/-- The two-word path of `__fixdfti`: for `2^64 ≤ |x| < 2^127`, the halves are those of
`±m · 2^(E - 1085)` (`m = (2^52 + f) · 2^10`), the value `±(2^52 + f) · 2^(E - 1075)`. -/
theorem fixdfti_two_word (x : BitVec 64) (h1 : 0x43f0000000000000 ≤ x.toNat % 2 ^ 63)
    (h2 : x.toNat % 2 ^ 63 < 0x47e0000000000000) :
    (fixdftiSm x).sshiftRight ((x <<< 1 >>> 53 + 0xfffffffffffffbc2#64 ^^^ 63#64).toNat % 64) ++
      fixdftiSm x <<< 1 <<< ((x <<< 1 >>> 53 + 0xfffffffffffffbc2#64).toNat % 64) =
      if 2 ^ 63 ≤ x.toNat then
        -BitVec.ofNat 128 ((2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat % 2 ^ 63 / 2 ^ 52 - 1075))
      else BitVec.ofNat 128 ((2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat % 2 ^ 63 / 2 ^ 52 - 1075)) := by
  have hn := x.isLt
  have hf : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have h53 : (x <<< 1 >>> 53).toNat = x.toNat % 2 ^ 63 / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    omega
  generalize hE : x.toNat % 2 ^ 63 / 2 ^ 52 = E at h53 ⊢
  have hE1 : 1087 ≤ E := by omega
  have hE2 : E ≤ 1149 := by omega
  have hk : (x <<< 1 >>> 53 + 0xfffffffffffffbc2#64).toNat = E - 1086 := by
    rw [BitVec.toNat_add, h53]
    simp only [BitVec.toNat_ofNat]
    omega
  have hk64 : E - 1086 < 64 := by omega
  have hx := toi128_xor63 ⟨_, hk64⟩
  simp only at hx
  have hk' : (x <<< 1 >>> 53 + 0xfffffffffffffbc2#64 ^^^ 63#64).toNat % 64 =
      64 - (E - 1085) := by
    rw [BitVec.toNat_xor, hk, show (63#64).toNat = 63 from rfl, hx]
    omega
  rw [hk', hk, Nat.mod_eq_of_lt hk64, show E - 1086 = (E - 1085) - 1 by omega,
    toi128_shl_sext _ _ (by omega) (by omega)]
  unfold fixdftiSm
  rw [sshiftRight63]
  have hm := fixdfti_m62_toNat x
  generalize x <<< 10 &&& 0x3ffffffffffffc00#64 ||| 0x4000000000000000#64 = m at hm
  have hv : m.toNat * 2 ^ (E - 1085) =
      (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075) := by
    rw [hm, Nat.mul_assoc, ← Nat.pow_add, show 10 + (E - 1085) = E - 1075 by omega]
  have hb : (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075) < 2 ^ 127 :=
    calc (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075) < 2 ^ 53 * 2 ^ 74 :=
          Nat.mul_lt_mul_of_lt_of_le (by omega)
            (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
      _ = 2 ^ 127 := by decide
  have hz : m.setWidth 128 <<< (E - 1085) =
      BitVec.ofNat 128 ((2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (E - 1075)) := by
    apply BitVec.eq_of_toNat_eq
    rw [toi128_zext_shl_toNat _ _ (by rw [hv]; omega), hv, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide))]
  have hmsb : m.msb = false := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not]; omega
  by_cases hs : 2 ^ 63 ≤ x.toNat
  · simp only [hs, ite_true]
    rw [toi128_xor_allOnes_sub, toi128_signExtend_neg _ (by omega) (by omega),
      toi128_neg_shiftLeft, hz]
  · simp only [hs, ite_false, BitVec.xor_zero, BitVec.sub_zero]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb, hz]

/-- The bytecode is `__fixunsdfti`'s on `|x|`, saturated at `2^127` and signed. -/
theorem fixdfti_eq_abs (x : BitVec 64) :
    fixdftiHi x ++ fixdftiLo x =
      if 2 ^ 127 ≤ (fixunsdftiHi (absBits x) ++ fixunsdftiLo (absBits x)).toNat then
        (if sign x then BitVec.ofNat 128 (2 ^ 127) else BitVec.ofNat 128 (2 ^ 127 - 1))
      else if sign x then -(fixunsdftiHi (absBits x) ++ fixunsdftiLo (absBits x))
      else fixunsdftiHi (absBits x) ++ fixunsdftiLo (absBits x) := by
  have hp := absBits_toNat x
  have hx := x.isLt
  have h1 : (x <<< 1).toNat = 2 * (x.toNat % 2 ^ 63) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h11 : x <<< 11 = absBits x <<< 11 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hp]
    omega
  have h53 : (x <<< 1) >>> 53 = absBits x >>> 52 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, h1, hp]
    omega
  have hsx : sign x = decide (2 ^ 63 ≤ x.toNat) := rfl
  have hf : x.toNat % 2 ^ 52 = (absBits x).toNat % 2 ^ 52 := by rw [hp]; omega
  by_cases c3 : x.toNat % 2 ^ 63 < 0x47e0000000000000
  · by_cases c3' : 0x43f0000000000000 ≤ x.toNat % 2 ^ 63
    · -- `[2^64, 2^127)`: two words
      have hl : fixdftiLo x = fixdftiSm x <<< 1 <<<
          ((x <<< 1 >>> 53 + 0xfffffffffffffbc2#64).toNat % 64) := by
        unfold fixdftiLo
        simp only [BitVec.lt_def, h1, BitVec.toNat_ofNat]
        simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
      have hh : fixdftiHi x = (fixdftiSm x).sshiftRight
          ((x <<< 1 >>> 53 + 0xfffffffffffffbc2#64 ^^^ 63#64).toNat % 64) := by
        unfold fixdftiHi
        simp only [BitVec.lt_def, h1, BitVec.toNat_ofNat]
        simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
      have hU : fixunsdftiHi (absBits x) ++ fixunsdftiLo (absBits x) =
          BitVec.ofNat 128 ((2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat % 2 ^ 63 / 2 ^ 52 - 1075)) := by
        unfold fixunsdftiHi fixunsdftiLo
        simp only [BitVec.lt_def, hp, BitVec.toNat_ofNat]
        simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
        rw [fixunsdfti_two_word _ (by omega) (by omega), ← hf, hp]
      have hb : (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat % 2 ^ 63 / 2 ^ 52 - 1075) < 2 ^ 127 :=
        calc (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ (x.toNat % 2 ^ 63 / 2 ^ 52 - 1075)
            < 2 ^ 53 * 2 ^ 74 :=
              Nat.mul_lt_mul_of_lt_of_le (by omega)
                (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
          _ = 2 ^ 127 := by decide
      rw [hl, hh, fixdfti_two_word x c3' c3, hU, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide)), ite_eq_right (Nat.not_le.2 hb), hsx]
      by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs]
    by_cases c1 : x.toNat % 2 ^ 63 < 0x3ff0000000000000
    · -- `|x| < 1`: 0
      unfold fixdftiHi fixdftiLo fixunsdftiHi fixunsdftiLo
      simp only [BitVec.lt_def, h1, hp, BitVec.toNat_ofNat]
      simp (disch := omega) only [toi128_ite_pos]
      by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hsx, hs] <;> decide
    · -- `[1, 2^64)`: one word, negated for a negative `x`
      unfold fixdftiHi fixdftiLo fixunsdftiHi fixunsdftiLo
      simp only [BitVec.lt_def, h1, hp, BitVec.toNat_ofNat]
      simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
      rw [h11, h53]
      have hc := conv_toNat (absBits x) (by omega) (by omega)
      generalize ((absBits x <<< 11) ||| 9223372036854775808#64) >>>
        ((1086#64 - absBits x >>> 52).toNat % 64) = r at hc ⊢
      have hr1 : 1 ≤ r.toNat := by
        rw [hc]
        have : (2 ^ 52 + (absBits x).toNat % 2 ^ 52) * 2 ^ 11 ≥ 2 ^ 63 := by omega
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) this)
      have hr := r.isLt
      rw [toi128_zero_append, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        ite_eq_right (by omega), sshiftRight63, hsx]
      by_cases hs : 2 ^ 63 ≤ x.toNat
      · simp only [hs, ite_true, decide_true, toi128_xor_allOnes_sub]
        rw [show BitVec.allOnes 64 = -1#64 by decide, toi128_neg_append _ (by omega)]
      · simp only [hs, ite_false, decide_false, Bool.false_eq_true, BitVec.xor_zero,
          BitVec.sub_zero]
        exact toi128_zero_append r
  · by_cases c4 : x.toNat % 2 ^ 63 ≤ 0x7ff0000000000000
    · -- `[2^127, ∞]`: saturate by the sign
      have hU : 2 ^ 127 ≤ (fixunsdftiHi (absBits x) ++ fixunsdftiLo (absBits x)).toNat := by
        by_cases c5 : x.toNat % 2 ^ 63 < 0x47f0000000000000
        · unfold fixunsdftiHi fixunsdftiLo
          simp only [BitVec.lt_def, hp, BitVec.toNat_ofNat]
          simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
          rw [fixunsdfti_two_word _ (by omega) (by omega), hp]
          have hb : (2 ^ 52 + x.toNat % 2 ^ 63 % 2 ^ 52) * 2 ^ (x.toNat % 2 ^ 63 / 2 ^ 52 - 1075)
              < 2 ^ 128 :=
            calc (2 ^ 52 + x.toNat % 2 ^ 63 % 2 ^ 52) * 2 ^ (x.toNat % 2 ^ 63 / 2 ^ 52 - 1075)
                < 2 ^ 53 * 2 ^ 75 :=
                  Nat.mul_lt_mul_of_lt_of_le (by omega)
                    (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
              _ = 2 ^ 128 := by decide
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
            show x.toNat % 2 ^ 63 / 2 ^ 52 - 1075 = 75 by omega]
          calc 2 ^ 127 = 2 ^ 52 * 2 ^ 75 := by decide
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        · unfold fixunsdftiHi fixunsdftiLo
          simp only [BitVec.lt_def, hp, BitVec.toNat_ofNat]
          simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
          rw [toi128_allOnes]
          decide
      rw [ite_eq_left hU]
      unfold fixdftiHi fixdftiLo
      simp only [BitVec.lt_def, h1, BitVec.toNat_ofNat]
      simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
      rw [sshiftRight63, hsx]
      by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hs] <;> decide
    · -- NaN: 0
      unfold fixdftiHi fixdftiLo fixunsdftiHi fixunsdftiLo
      simp only [BitVec.lt_def, h1, hp, BitVec.toNat_ofNat]
      simp (disch := omega) only [toi128_ite_pos, toi128_ite_neg]
      by_cases hs : 2 ^ 63 ≤ x.toNat <;> simp [hsx, hs] <;> decide

/-- The transcription is the model: `fixdftiHi x ++ fixdftiLo x = toInt128Sat x` for every
bit pattern. -/
theorem fixdfti_eq (x : BitVec 64) : fixdftiHi x ++ fixdftiLo x = toInt128Sat x := by
  rw [fixdfti_eq_abs, fixunsdfti_eq, fixdfti_toInt128Sat_eq]

end Builtins.Float
