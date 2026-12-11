import Builtins.Float.MinMax
import Builtins.Float.CmpSf
import Ieee754.Binary32.MinMax

/-!
# `fminimum_numf`, `fmaximum_numf`, `fminimumf`, `fmaximumf`: the transcriptions and their meaning

The four functions of `src/float/{fminimum_numf,fmaximum_numf,fminimumf,fmaximumf}.rs`
share `src/float/minmaxf.rs`, the f32 twin of `minmax.rs`: each operand register is
taken as its f32 bits shifted into the high half (`x << 32`, whatever the high half held),
the NaN test is `x << 33 > 0xff00000000000000`, `pick_lt` (`pickLt`, shared with the f64
functions, `Builtins/Float/MinMax.lean`) picks between the shifted keys by signed
comparisons, and the result is the picked operand's key shifted back down
(`x << 32 >> 32`: the f32 bits, zero-extended), or `0x7fc00000` (`f32::NAN`).
`fminimumNumfImpl` and its twins transcribe them in `BitVec 64`. This module proves, with
no reference to the bytecode, that they compute the model's operations
(`Ieee754/Binary32/MinMax.lean`) on the low halves of the registers (`f32Arg`), up to the
payload of a quiet NaN, and that the result register is below `2^32`:

* `minmaxf_nan_iff`: the shifted NaN test is the model's `isNaN` of the low half.
* `minmaxf_tkey`: an integer image of the binary32 patterns, strictly monotone in the
  order of the min/max operations on the non-NaN ones (`minmaxf_ltMinMax_iff`: `-0 < +0`),
  and injective; `magSf`'s monotonicity (`Builtins/Float/CmpSf.lean`) relates it to the
  model's `scaled`.
* `minmaxf_pickCond_tkey`: on the shifted keys, `pickLt` returns its third argument only
  if `minmaxf_tkey` of the first low half is at most the second's, its fourth only if at
  least.
* `fminimumNumfImpl_agrees` and its twins: the result register is below `2^32`, and its
  low half `AgreesQNaN` with the model's result.
-/

namespace Builtins.Float

open Ieee754

/-! ## The transcriptions -/

/-- `is_nan(x << 32)` (`src/float/minmaxf.rs`): `x << 33 > 0xff00000000000000`. -/
abbrev nanF (x : BitVec 64) : Prop := 0xff00000000000000#64 < x <<< 33

/-- `f32::NAN`, zero-extended: the result for a NaN result. -/
abbrev qnanF : BitVec 64 := 0x7fc00000#64

/-- The f32 of a register, zero-extended: `(x << 32) >> 32`. -/
abbrev loF (x : BitVec 64) : BitVec 64 := x <<< 32 >>> 32

/-- `fminimum_numf`: `f32::NAN` if both are NaN, `b` if `a` is, `a` if `b` is, else the
lesser. -/
def fminimumNumfImpl (a b : BitVec 64) : BitVec 64 :=
  if nanF a then (if nanF b then qnanF else loF b) else if nanF b then loF a
  else pickLt (a <<< 32) (b <<< 32) (loF a) (loF b)

/-- `fmaximum_numf`: `f32::NAN` if both are NaN, `b` if `a` is, `a` if `b` is, else the
greater. -/
def fmaximumNumfImpl (a b : BitVec 64) : BitVec 64 :=
  if nanF a then (if nanF b then qnanF else loF b) else if nanF b then loF a
  else pickLt (b <<< 32) (a <<< 32) (loF a) (loF b)

/-- `fminimumf`: `f32::NAN` if either is NaN, else the lesser. -/
def fminimumfImpl (a b : BitVec 64) : BitVec 64 :=
  if nanF a then qnanF else if nanF b then qnanF
  else pickLt (a <<< 32) (b <<< 32) (loF a) (loF b)

/-- `fmaximumf`: `f32::NAN` if either is NaN, else the greater. -/
def fmaximumfImpl (a b : BitVec 64) : BitVec 64 :=
  if nanF a then qnanF else if nanF b then qnanF
  else pickLt (b <<< 32) (a <<< 32) (loF a) (loF b)

/-! ## The register pieces -/

/-- The bytecode's `if y s> -1` is `pickLt`'s `¬ y <s 0` (a `vcgen_tac` rewrite: `omega`
does not see through the shifted registers). -/
theorem minmaxf_allOnes_slt (y : BitVec 64) :
    (18446744073709551615#64).slt y = !(y.slt 0#64) := by
  rw [slt_sval, slt_sval, show sval 18446744073709551615#64 = -1 from rfl,
    show sval 0#64 = 0 from rfl]
  have := y.isLt
  unfold sval
  split <;> (apply Bool.eq_iff_iff.mpr; simp) <;> omega

theorem minmaxf_nan_iff (a : BitVec 64) :
    nanF a ↔ Binary32.isNaN (f32Arg a) = true := by
  rw [isNaNSf_iff_bits, toNat_f32Arg]
  have := a.isLt
  simp only [nanF, BitVec.lt_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  show 0xff00000000000000 < a.toNat * 2 ^ 33 % 2 ^ 64 ↔ _
  omega

theorem minmaxf_toNat_loF (a : BitVec 64) : (loF a).toNat = (f32Arg a).toNat := by
  rw [BitVec.toNat_ushiftRight, toNat_shl32, Nat.shiftRight_eq_div_pow,
    Nat.mul_div_cancel _ (by decide)]

theorem minmaxf_loF_lt (a : BitVec 64) : (loF a).toNat < 2 ^ 32 := by
  rw [minmaxf_toNat_loF]; exact (f32Arg a).isLt

theorem minmaxf_f32Arg_loF (a : BitVec 64) : f32Arg (loF a) = f32Arg a :=
  BitVec.eq_of_toNat_eq (by rw [toNat_f32Arg, minmaxf_toNat_loF, toNat_f32Arg]; omega)

/-! ## The order key -/

/-- The bits below the sign as an integer, negated below `0` for a negative pattern
(`-0 ↦ -1`): strictly monotone in the min/max order on the non-NaN patterns. -/
def minmaxf_tkey (x : Binary32.Bits) : Int :=
  if 2 ^ 31 ≤ x.toNat then -((x.toNat % 2 ^ 31 : Nat) : Int) - 1
  else ((x.toNat % 2 ^ 31 : Nat) : Int)

theorem minmaxf_eq_of_tkey_eq {x y : Binary32.Bits} (h : minmaxf_tkey x = minmaxf_tkey y) :
    x = y := by
  have := x.isLt
  have := y.isLt
  apply BitVec.eq_of_toNat_eq
  unfold minmaxf_tkey at h
  split at h <;> split at h <;> omega

/-- On the non-NaN patterns, `ltMinMax` is the order of `minmaxf_tkey`. -/
theorem minmaxf_ltMinMax_iff (x y : Binary32.Bits) (hx : x.toNat % 2 ^ 31 ≤ 0x7f800000)
    (hy : y.toNat % 2 ^ 31 ≤ 0x7f800000) :
    Binary32.ltMinMax x y = true ↔ minmaxf_tkey x < minmaxf_tkey y := by
  have hX := x.isLt
  have hY := y.isLt
  have hord : (x.toNat % 2 ^ 31 < y.toNat % 2 ^ 31 ∧
        magSf (x.toNat % 2 ^ 31) < magSf (y.toNat % 2 ^ 31)) ∨
      (x.toNat % 2 ^ 31 = y.toNat % 2 ^ 31 ∧
        magSf (x.toNat % 2 ^ 31) = magSf (y.toNat % 2 ^ 31)) ∨
      (y.toNat % 2 ^ 31 < x.toNat % 2 ^ 31 ∧
        magSf (y.toNat % 2 ^ 31) < magSf (x.toNat % 2 ^ 31)) := by
    rcases Nat.lt_trichotomy (x.toNat % 2 ^ 31) (y.toNat % 2 ^ 31) with h | h | h
    · exact Or.inl ⟨h, magSf_lt h hy⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h]⟩)
    · exact Or.inr (Or.inr ⟨h, magSf_lt h hx⟩)
  have hz : ∀ n, n ≤ 0x7f800000 →
      (n = 0 ∧ magSf n = 0) ∨ (0 < n ∧ 0 < magSf n) := fun n hn => by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl ⟨h, by rw [h, magSf_zero]⟩
    · have := magSf_lt h hn
      rw [magSf_zero] at this
      exact Or.inr ⟨h, this⟩
  have hzx := hz _ hx
  have hzy := hz _ hy
  clear hz
  unfold Binary32.ltMinMax Binary32.lt Binary32.eq minmaxf_tkey
  rw [scaledSf_decode x hx, scaledSf_decode y hy]
  simp only [Binary32.sign, Binary64.signed]
  generalize magSf (x.toNat % 2 ^ 31) = kx at *
  generalize magSf (y.toNat % 2 ^ 31) = ky at *
  by_cases sx : 2 ^ 31 ≤ x.toNat <;> by_cases sy : 2 ^ 31 ≤ y.toNat <;>
    simp [sx, sy] <;> omega

/-- `pickLt` on the shifted registers returns its third argument only if the first low
half's key is at most the second's, its fourth only if at least. -/
theorem minmaxf_pickCond_tkey (a b : BitVec 64) :
    (pickCond (a <<< 32) (b <<< 32) = true → minmaxf_tkey (f32Arg a) ≤ minmaxf_tkey (f32Arg b)) ∧
    (pickCond (a <<< 32) (b <<< 32) = false → minmaxf_tkey (f32Arg b) ≤ minmaxf_tkey (f32Arg a)) := by
  have hA := (f32Arg a).isLt
  have hB := (f32Arg b).isLt
  unfold pickCond minmaxf_tkey
  simp only [slt_sval, sval, toNat_shl32, BitVec.toNat_ofNat, Nat.zero_mod]
  generalize (f32Arg a).toNat = x at *
  generalize (f32Arg b).toNat = y at *
  constructor <;> intro h <;> (repeat' split) <;> (repeat' split at h) <;> simp_all <;> omega

/-! ## The model's operations on non-NaN operands -/

theorem minmaxf_not_nan_bits {x : Binary32.Bits} (h : Binary32.isNaN x = false) :
    x.toNat % 2 ^ 31 ≤ 0x7f800000 := by
  have h2 : ¬ 0x7f800000 < x.toNat % 2 ^ 31 := fun h' => by
    rw [← isNaNSf_iff_bits] at h'; simp_all
  omega

/-- The lesser of the two non-NaN low halves. -/
theorem minmaxf_lesser_eq {a b : BitVec 64} (ha : Binary32.isNaN (f32Arg a) = false)
    (hb : Binary32.isNaN (f32Arg b) = false) :
    (if Binary32.ltMinMax (f32Arg b) (f32Arg a) then f32Arg b else f32Arg a) =
      if pickCond (a <<< 32) (b <<< 32) then f32Arg a else f32Arg b := by
  have hi := minmaxf_ltMinMax_iff _ _ (minmaxf_not_nan_bits hb) (minmaxf_not_nan_bits ha)
  have hc := minmaxf_pickCond_tkey a b
  cases h : pickCond (a <<< 32) (b <<< 32)
  · have := hc.2 h
    by_cases hl : minmaxf_tkey (f32Arg b) < minmaxf_tkey (f32Arg a)
    · simp [hi.mpr hl]
    · have hl' : Binary32.ltMinMax (f32Arg b) (f32Arg a) = false := by
        cases h' : Binary32.ltMinMax (f32Arg b) (f32Arg a)
        · rfl
        · exact absurd (hi.mp h') hl
      simp only [hl', Bool.false_eq_true, ite_false]
      exact minmaxf_eq_of_tkey_eq (by omega)
  · have := hc.1 h
    have hl' : Binary32.ltMinMax (f32Arg b) (f32Arg a) = false := by
      cases h' : Binary32.ltMinMax (f32Arg b) (f32Arg a)
      · rfl
      · have := hi.mp h'; omega
    simp [hl']

/-- The greater of the two non-NaN low halves. -/
theorem minmaxf_greater_eq {a b : BitVec 64} (ha : Binary32.isNaN (f32Arg a) = false)
    (hb : Binary32.isNaN (f32Arg b) = false) :
    (if Binary32.ltMinMax (f32Arg a) (f32Arg b) then f32Arg b else f32Arg a) =
      if pickCond (b <<< 32) (a <<< 32) then f32Arg a else f32Arg b := by
  have hi := minmaxf_ltMinMax_iff _ _ (minmaxf_not_nan_bits ha) (minmaxf_not_nan_bits hb)
  have hc := minmaxf_pickCond_tkey b a
  cases h : pickCond (b <<< 32) (a <<< 32)
  · have := hc.2 h
    by_cases hl : minmaxf_tkey (f32Arg a) < minmaxf_tkey (f32Arg b)
    · simp [hi.mpr hl]
    · have hl' : Binary32.ltMinMax (f32Arg a) (f32Arg b) = false := by
        cases h' : Binary32.ltMinMax (f32Arg a) (f32Arg b)
        · rfl
        · exact absurd (hi.mp h') hl
      simp only [hl', Bool.false_eq_true, ite_false]
      exact minmaxf_eq_of_tkey_eq (by omega)
  · have := hc.1 h
    have hl' : Binary32.ltMinMax (f32Arg a) (f32Arg b) = false := by
      cases h' : Binary32.ltMinMax (f32Arg a) (f32Arg b)
      · rfl
      · have := hi.mp h'; omega
    simp [hl']

/-! ## The four operations -/

/-- What every result satisfies: below `2^32`, and its low half agrees with `m`. -/
def MinMaxFOk (m : Binary32.Bits) (r : BitVec 64) : Prop :=
  r.toNat < 2 ^ 32 ∧ Binary32.AgreesQNaN m (f32Arg r)

theorem minmaxf_ok_qnan : MinMaxFOk Binary32.nanBits qnanF := ⟨by decide, by decide⟩

/-- A non-NaN operand, returned zero-extended. -/
theorem minmaxf_ok_lo {a : BitVec 64} (h : Binary32.isNaN (f32Arg a) = false) :
    MinMaxFOk (f32Arg a) (loF a) := by
  refine ⟨minmaxf_loF_lt a, ?_⟩
  unfold Binary32.AgreesQNaN; rw [h, minmaxf_f32Arg_loF]; rfl

/-- `pickLt` of two zero-extended non-NaN operands. -/
theorem minmaxf_ok_pick {a b : BitVec 64} (x y : BitVec 64)
    (ha : Binary32.isNaN (f32Arg a) = false) (hb : Binary32.isNaN (f32Arg b) = false) :
    MinMaxFOk (if pickCond x y then f32Arg a else f32Arg b) (pickLt x y (loF a) (loF b)) := by
  rw [pickLt_eq_cond]
  cases pickCond x y
  · exact minmaxf_ok_lo hb
  · exact minmaxf_ok_lo ha

theorem fminimumNumfImpl_agrees (a b : BitVec 64) :
    MinMaxFOk (Binary32.minimumNumber (f32Arg a) (f32Arg b)) (fminimumNumfImpl a b) := by
  unfold Binary32.minimumNumber fminimumNumfImpl
  simp only [minmaxf_nan_iff]
  cases ha : Binary32.isNaN (f32Arg a) <;> cases hb : Binary32.isNaN (f32Arg b) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true]
  · rw [minmaxf_lesser_eq ha hb]; exact minmaxf_ok_pick _ _ ha hb
  · exact minmaxf_ok_lo ha
  · exact minmaxf_ok_lo hb
  · exact minmaxf_ok_qnan

theorem fmaximumNumfImpl_agrees (a b : BitVec 64) :
    MinMaxFOk (Binary32.maximumNumber (f32Arg a) (f32Arg b)) (fmaximumNumfImpl a b) := by
  unfold Binary32.maximumNumber fmaximumNumfImpl
  simp only [minmaxf_nan_iff]
  cases ha : Binary32.isNaN (f32Arg a) <;> cases hb : Binary32.isNaN (f32Arg b) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true]
  · rw [minmaxf_greater_eq ha hb]; exact minmaxf_ok_pick _ _ ha hb
  · exact minmaxf_ok_lo ha
  · exact minmaxf_ok_lo hb
  · exact minmaxf_ok_qnan

theorem fminimumfImpl_agrees (a b : BitVec 64) :
    MinMaxFOk (Binary32.minimum (f32Arg a) (f32Arg b)) (fminimumfImpl a b) := by
  unfold Binary32.minimum fminimumfImpl
  simp only [minmaxf_nan_iff]
  cases ha : Binary32.isNaN (f32Arg a) <;> cases hb : Binary32.isNaN (f32Arg b) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Bool.or_false, Bool.or_true]
  · rw [minmaxf_lesser_eq ha hb]; exact minmaxf_ok_pick _ _ ha hb
  all_goals exact minmaxf_ok_qnan

theorem fmaximumfImpl_agrees (a b : BitVec 64) :
    MinMaxFOk (Binary32.maximum (f32Arg a) (f32Arg b)) (fmaximumfImpl a b) := by
  unfold Binary32.maximum fmaximumfImpl
  simp only [minmaxf_nan_iff]
  cases ha : Binary32.isNaN (f32Arg a) <;> cases hb : Binary32.isNaN (f32Arg b) <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Bool.or_false, Bool.or_true]
  · rw [minmaxf_greater_eq ha hb]; exact minmaxf_ok_pick _ _ ha hb
  all_goals exact minmaxf_ok_qnan

end Builtins.Float
