import Ieee754.Binary32
import Builtins.Float.Cmp
import Builtins.Float.CmpLe
import Builtins.Float.CmpSfSpec

/-!
# The f32 comparisons `__gesf2` … `__unordsf2`, and their meaning

`__gesf2`/`__gtsf2` compile to one body, `__lesf2`/`__ltsf2`/`__eqsf2`/`__nesf2` to
another, `__unordsf2` to a third (`src/float/cmpsf.rs`). `cmpSfGtGe`, `cmpSfLe` and
`unordSfBits` transcribe them in `BitVec 64` on the argument registers (the `if`
conditions are the ones the bytecode tests: the NaN tests on the bits below bit 31, the
signed comparison of the registers shifted left by 32, which is the `i32` comparison of
their low halves). This module proves, with no reference to the bytecode, what they
compute in terms of `Ieee754.Binary32` on the low halves (`f32Arg`), whatever the high
halves hold:

* `cmpSfGtGe_range`, `cmpSfGtGe_ge`, `cmpSfGtGe_gt`: `-1`, `0` or `1`, and `≥ 0` / `> 0`
  iff `ge` / `gt`;
* `cmpSfLe_eq_leResultSf`: the exact value `leResultSf`, and `leResultSf_*` what a caller
  reads off it (as an `i64` or as the `i32` of its low half);
* `unordSfBits_eq_unordResultSf`, `unordResultSf_ne`, `lo32_unordResultSf_ne`.

As for f64 (`Cmp.lean`), the core is `cmpSfGtGe_eq_cmp3`: on non-NaN operands the result
is the three-way comparison of `keySf a` and `keySf b`, the model's integer images
(`scaled ∘ decode`), the sign applied to `magSf` of the bits below the sign, which is
strictly increasing on `0 .. 0x7f800000` (`magSf_lt`).
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (signed)

/-- The bytecode of `__gesf2`/`__gtsf2` (`cmp_f32_gt_ge`): `-1` if either operand is NaN;
`0` for `±0` against `±0`; otherwise the signed comparison of the bit patterns (shifted
into the high half), reversed when both are negative. -/
def cmpSfGtGe (a b : BitVec 64) : BitVec 64 :=
  if 0x7f800000#64 < a &&& 0x7fffffff#64 then -1
  else if 0x7f800000#64 < b &&& 0x7fffffff#64 then -1
  else if (b &&& 0x7fffffff#64) ||| (a &&& 0x7fffffff#64) = 0 then 0
  else if (-1#64).slt ((b <<< 32) &&& (a <<< 32)) then
    (if (a <<< 32).slt (b <<< 32) then -1 else if a <<< 32 = b <<< 32 then 0 else 1)
  else (if (b <<< 32).slt (a <<< 32) then -1 else if a <<< 32 = b <<< 32 then 0 else 1)

/-- The bytecode of `__lesf2`/`__ltsf2`/`__eqsf2`/`__nesf2` (`cmp_f32_le`): `cmpSfGtGe` but
`1` when unordered. -/
def cmpSfLe (a b : BitVec 64) : BitVec 64 :=
  if 0x7f800000#64 < a &&& 0x7fffffff#64 then 1
  else if 0x7f800000#64 < b &&& 0x7fffffff#64 then 1
  else if (b &&& 0x7fffffff#64) ||| (a &&& 0x7fffffff#64) = 0 then 0
  else if (-1#64).slt ((b <<< 32) &&& (a <<< 32)) then
    (if (a <<< 32).slt (b <<< 32) then -1 else if a <<< 32 = b <<< 32 then 0 else 1)
  else (if (b <<< 32).slt (a <<< 32) then -1 else if a <<< 32 = b <<< 32 then 0 else 1)

/-- The bytecode of `__unordsf2` (`unord_f32`). -/
def unordSfBits (a b : BitVec 64) : BitVec 64 :=
  (if 0x7f800000#64 < b &&& 0x7fffffff#64 then 1 else 0) |||
  (if 0x7f800000#64 < a &&& 0x7fffffff#64 then 1 else 0)

/-! ## The f32 in a register -/

theorem toNat_f32Arg (a : BitVec 64) : (f32Arg a).toNat = a.toNat % 2 ^ 32 := by
  simp [f32Arg, BitVec.toNat_setWidth]

theorem toNat_and_abs32 (a : BitVec 64) :
    (a &&& 0x7fffffff#64).toNat = (f32Arg a).toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7fffffff#64).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, toNat_f32Arg]
  omega

theorem nanSf_bits_iff (a : BitVec 64) :
    0x7f800000#64 < a &&& 0x7fffffff#64 ↔ 0x7f800000 < (f32Arg a).toNat % 2 ^ 31 := by
  rw [BitVec.lt_def, toNat_and_abs32]; simp

/-- The register shifted left by 32: the f32 bits in the high half. -/
theorem toNat_shl32 (a : BitVec 64) : (a <<< 32).toNat = (f32Arg a).toNat * 2 ^ 32 := by
  rw [BitVec.toNat_shiftLeft, toNat_f32Arg]
  have := Nat.mod_lt a.toNat (show 0 < 2 ^ 32 by decide)
  rw [Nat.shiftLeft_eq]
  omega

/-! ## The magnitude of a non-NaN value -/

/-- `scaled` of the nonnegative binary32 value whose bits (sign clear) are `n`. -/
def magSf (n : Nat) : Nat :=
  if n / 2 ^ 23 = 255 then 2 ^ 280
  else if n / 2 ^ 23 = 0 then n % 2 ^ 23
  else (2 ^ 23 + n % 2 ^ 23) * 2 ^ (n / 2 ^ 23 - 1)

theorem magSf_lt_pow (n : Nat) (h : n / 2 ^ 23 ≤ 254) :
    magSf n < 2 ^ (n / 2 ^ 23 + 23) := by
  unfold magSf
  rw [ite_eq_right (by omega)]
  split
  · next h0 => rw [h0]; exact Nat.mod_lt _ (by decide)
  · next h0 =>
    have : 2 ^ (n / 2 ^ 23 + 23) = 2 ^ 24 * 2 ^ (n / 2 ^ 23 - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right (by have := Nat.mod_lt n (show 2 ^ 23 > 0 by decide); omega)
      (Nat.two_pow_pos _)

theorem pow_le_magSf (n : Nat) (h1 : 1 ≤ n / 2 ^ 23) (h : n / 2 ^ 23 ≤ 254) :
    2 ^ (n / 2 ^ 23 + 22) ≤ magSf n := by
  unfold magSf
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have : 2 ^ (n / 2 ^ 23 + 22) = 2 ^ 23 * 2 ^ (n / 2 ^ 23 - 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [this]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem magSf_lt {n m : Nat} (hnm : n < m) (hm : m ≤ 0x7f800000) : magSf n < magSf m := by
  have hEn : n / 2 ^ 23 ≤ 254 := by omega
  have hEle : n / 2 ^ 23 ≤ m / 2 ^ 23 := Nat.div_le_div_right (Nat.le_of_lt hnm)
  by_cases hF : m / 2 ^ 23 = 255
  · have h1 := magSf_lt_pow n hEn
    have h2 := Nat.pow_le_pow_right (n := 2) (by decide) (show n / 2 ^ 23 + 23 ≤ 277 by omega)
    have h3 := Nat.pow_lt_pow_right (a := 2) (by decide) (show 277 < 280 by decide)
    have : magSf m = 2 ^ 280 := by unfold magSf; rw [ite_eq_left hF]
    omega
  have hFm : m / 2 ^ 23 ≤ 254 := by omega
  by_cases hlt : n / 2 ^ 23 < m / 2 ^ 23
  · have h1 := magSf_lt_pow n hEn
    have h2 : 2 ^ (n / 2 ^ 23 + 23) ≤ 2 ^ (m / 2 ^ 23 + 22) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := pow_le_magSf m (by omega) hFm
    omega
  · have hE : n / 2 ^ 23 = m / 2 ^ 23 := by omega
    have hf : n % 2 ^ 23 < m % 2 ^ 23 := by omega
    unfold magSf
    rw [ite_eq_right (by omega), ite_eq_right hF, hE]
    split
    · exact hf
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)

theorem magSf_zero : magSf 0 = 0 := by
  unfold magSf; simp

/-! ## `scaled ∘ decode` on the bits -/

theorem scaledSf_decode_nan (x : Binary32.Bits) (h : 0x7f800000 < x.toNat % 2 ^ 31) :
    Binary32.scaled (Binary32.decode x) = none := by
  have hx := x.isLt
  unfold Binary32.decode Binary32.biasedExp Binary32.fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  rfl

theorem scaledSf_decode (x : Binary32.Bits) (h : x.toNat % 2 ^ 31 ≤ 0x7f800000) :
    Binary32.scaled (Binary32.decode x) =
      some (signed (Binary32.sign x) (magSf (x.toNat % 2 ^ 31))) := by
  have hx := x.isLt
  have hE : x.toNat / 2 ^ 23 % 2 ^ 8 = x.toNat % 2 ^ 31 / 2 ^ 23 := by omega
  have hf : x.toNat % 2 ^ 23 = x.toNat % 2 ^ 31 % 2 ^ 23 := by omega
  unfold Binary32.decode Binary32.biasedExp Binary32.fraction magSf
  simp only [hE, hf]
  generalize x.toNat % 2 ^ 31 = n at h
  by_cases h1 : n / 2 ^ 23 = 255
  · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h0 : n / 2 ^ 23 = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      split
      · next hz => rw [hz, signed_zero]; rfl
      · simp [Binary32.scaled]
    · rw [ite_eq_right h0, ite_eq_right h0]
      have : ((n / 2 ^ 23 : Nat) - 150 + 149 : Int).toNat = n / 2 ^ 23 - 1 := by omega
      simp only [Binary32.scaled, this]

/-! ## The three-way comparison -/

/-- The image of a non-NaN pattern under `scaled ∘ decode`. -/
def keySf (x : Binary32.Bits) : Int := signed (Binary32.sign x) (magSf (x.toNat % 2 ^ 31))

theorem cmpSfGtGe_eq_cmp3 (a b : BitVec 64)
    (ha : (f32Arg a).toNat % 2 ^ 31 ≤ 0x7f800000)
    (hb : (f32Arg b).toNat % 2 ^ 31 ≤ 0x7f800000) :
    cmpSfGtGe a b = cmp3 (keySf (f32Arg a)) (keySf (f32Arg b)) := by
  have hA := (f32Arg a).isLt
  have hB := (f32Arg b).isLt
  have hA' := toNat_shl32 a
  have hB' := toNat_shl32 b
  have hmsb : ∀ c : BitVec 64, (c <<< 32).msb = decide (2 ^ 31 ≤ (f32Arg c).toNat) := by
    intro c
    have h1 := toNat_shl32 c
    have h2 := (f32Arg c).isLt
    rw [BitVec.msb_eq_decide, h1]
    simp only [decide_eq_decide]
    omega
  have hsa : (-1#64).slt ((b <<< 32) &&& (a <<< 32)) =
      !((b <<< 32).msb && (a <<< 32).msb) := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_msb_cond ((b <<< 32) &&& (a <<< 32)),
      BitVec.msb_and]
    have ht := ((b <<< 32) &&& (a <<< 32)).isLt
    generalize ((b <<< 32) &&& (a <<< 32)).toNat = t at ht ⊢
    cases (b <<< 32).msb <;> cases (a <<< 32).msb <;> simp <;> omega
  have hzero : (b &&& 0x7fffffff#64) ||| (a &&& 0x7fffffff#64) = 0 ↔
      (f32Arg a).toNat % 2 ^ 31 = 0 ∧ (f32Arg b).toNat % 2 ^ 31 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_or, toNat_and_abs32, toNat_and_abs32]
    simp [Nat.or_eq_zero_iff, and_comm]
  have hord : ((f32Arg a).toNat % 2 ^ 31 < (f32Arg b).toNat % 2 ^ 31 ∧
        magSf ((f32Arg a).toNat % 2 ^ 31) < magSf ((f32Arg b).toNat % 2 ^ 31)) ∨
      ((f32Arg a).toNat % 2 ^ 31 = (f32Arg b).toNat % 2 ^ 31 ∧
        magSf ((f32Arg a).toNat % 2 ^ 31) = magSf ((f32Arg b).toNat % 2 ^ 31)) ∨
      ((f32Arg b).toNat % 2 ^ 31 < (f32Arg a).toNat % 2 ^ 31 ∧
        magSf ((f32Arg b).toNat % 2 ^ 31) < magSf ((f32Arg a).toNat % 2 ^ 31)) := by
    rcases Nat.lt_trichotomy ((f32Arg a).toNat % 2 ^ 31) ((f32Arg b).toNat % 2 ^ 31) with
      h | h | h
    · exact Or.inl ⟨h, magSf_lt h hb⟩
    · exact Or.inr (Or.inl ⟨h, by rw [h]⟩)
    · exact Or.inr (Or.inr ⟨h, magSf_lt h ha⟩)
  have hz : ∀ n, n ≤ 0x7f800000 →
      (n = 0 ∧ magSf n = 0) ∨ (0 < n ∧ 0 < magSf n) := fun n hn => by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inl ⟨h, by rw [h, magSf_zero]⟩
    · have := magSf_lt h hn
      rw [magSf_zero] at this
      exact Or.inr ⟨h, this⟩
  have hza := hz _ ha
  have hzb := hz _ hb
  clear hz
  have hti : ∀ c : BitVec 64, (c <<< 32).toInt =
      if 2 ^ 31 ≤ (f32Arg c).toNat then ((f32Arg c).toNat : Int) * 2 ^ 32 - 2 ^ 64
      else ((f32Arg c).toNat : Int) * 2 ^ 32 := by
    intro c
    have h1 := toNat_shl32 c
    have h2 := (f32Arg c).isLt
    rw [toInt_cond, h1]
    split <;> split <;> omega
  unfold cmpSfGtGe keySf cmp3
  rw [ite_eq_right (by rw [nanSf_bits_iff]; omega),
    ite_eq_right (by rw [nanSf_bits_iff]; omega), hsa,
    BitVec.slt_eq_decide, BitVec.slt_eq_decide, hti a, hti b, hmsb, hmsb]
  have heq : a <<< 32 = b <<< 32 ↔ (f32Arg a).toNat = (f32Arg b).toNat := by
    rw [← BitVec.toNat_inj, hA', hB']; omega
  simp only [hzero, heq, Binary32.sign, signed]
  clear hA' hB' hmsb hsa hti hzero heq
  generalize magSf ((f32Arg a).toNat % 2 ^ 31) = x at *
  generalize magSf ((f32Arg b).toNat % 2 ^ 31) = y at *
  by_cases sa : 2 ^ 31 ≤ (f32Arg a).toNat <;> by_cases sb : 2 ^ 31 ≤ (f32Arg b).toNat <;>
    simp only [sa, sb, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.not_true,
      Bool.not_false, ite_true, ite_false] <;>
    (repeat' split) <;>
    (try simp only [decide_eq_true_eq, Bool.false_eq_true, not_false_eq_true] at *) <;>
    first | rfl | (exfalso; omega)

/-! ## `__gesf2`, `__gtsf2` -/

theorem cmpSfGtGe_range (a b : BitVec 64) :
    cmpSfGtGe a b = -1 ∨ cmpSfGtGe a b = 0 ∨ cmpSfGtGe a b = 1 := by
  unfold cmpSfGtGe
  repeat' split
  all_goals simp

theorem cmpSfGtGe_nan_left (a b : BitVec 64) (h : 0x7f800000 < (f32Arg a).toNat % 2 ^ 31) :
    cmpSfGtGe a b = -1 := by
  unfold cmpSfGtGe
  rw [ite_eq_left ((nanSf_bits_iff a).2 h)]

theorem cmpSfGtGe_nan_right (a b : BitVec 64) (h : 0x7f800000 < (f32Arg b).toNat % 2 ^ 31) :
    cmpSfGtGe a b = -1 := by
  unfold cmpSfGtGe
  split
  · rfl
  · rw [ite_eq_left ((nanSf_bits_iff b).2 h)]

/-- `__gesf2`'s contract: the result is `≥ 0` iff `a ≥ b` (the low halves as binary32). -/
theorem cmpSfGtGe_ge (a b : BitVec 64) :
    0 ≤ (cmpSfGtGe a b).toInt ↔ Binary32.ge (f32Arg a) (f32Arg b) = true := by
  by_cases ha : 0x7f800000 < (f32Arg a).toNat % 2 ^ 31
  · rw [cmpSfGtGe_nan_left a b ha]
    simp only [Binary32.ge, Binary32.le, scaledSf_decode_nan _ ha, toInt_neg_one]
    cases Binary32.scaled (Binary32.decode (f32Arg b)) <;> simp
  by_cases hb : 0x7f800000 < (f32Arg b).toNat % 2 ^ 31
  · rw [cmpSfGtGe_nan_right a b hb]
    simp only [Binary32.ge, Binary32.le, scaledSf_decode_nan _ hb, toInt_neg_one]
    simp
  rw [cmpSfGtGe_eq_cmp3 a b (by omega) (by omega), toInt_cmp3]
  simp only [Binary32.ge, Binary32.le, scaledSf_decode _ (show (f32Arg a).toNat % 2 ^ 31 ≤ _ by omega),
    scaledSf_decode _ (show (f32Arg b).toNat % 2 ^ 31 ≤ _ by omega)]
  show _ ↔ decide (keySf (f32Arg b) ≤ keySf (f32Arg a)) = true
  generalize keySf (f32Arg a) = x
  generalize keySf (f32Arg b) = y
  split <;> (try split) <;> simp <;> omega

/-- `__gtsf2`'s contract: the result is `> 0` iff `a > b`. -/
theorem cmpSfGtGe_gt (a b : BitVec 64) :
    0 < (cmpSfGtGe a b).toInt ↔ Binary32.gt (f32Arg a) (f32Arg b) = true := by
  by_cases ha : 0x7f800000 < (f32Arg a).toNat % 2 ^ 31
  · rw [cmpSfGtGe_nan_left a b ha]
    simp only [Binary32.gt, Binary32.lt, scaledSf_decode_nan _ ha, toInt_neg_one]
    cases Binary32.scaled (Binary32.decode (f32Arg b)) <;> simp
  by_cases hb : 0x7f800000 < (f32Arg b).toNat % 2 ^ 31
  · rw [cmpSfGtGe_nan_right a b hb]
    simp only [Binary32.gt, Binary32.lt, scaledSf_decode_nan _ hb, toInt_neg_one]
    simp
  rw [cmpSfGtGe_eq_cmp3 a b (by omega) (by omega), toInt_cmp3]
  simp only [Binary32.gt, Binary32.lt, scaledSf_decode _ (show (f32Arg a).toNat % 2 ^ 31 ≤ _ by omega),
    scaledSf_decode _ (show (f32Arg b).toNat % 2 ^ 31 ≤ _ by omega)]
  show _ ↔ decide (keySf (f32Arg b) < keySf (f32Arg a)) = true
  generalize keySf (f32Arg a) = x
  generalize keySf (f32Arg b) = y
  split <;> (try split) <;> simp <;> omega

/-! ## `__lesf2`, `__ltsf2`, `__eqsf2`, `__nesf2` -/

theorem isNaNSf_iff_scaled (x : Binary32.Bits) :
    Binary32.isNaN x = true ↔ Binary32.scaled (Binary32.decode x) = none := by
  unfold Binary32.isNaN
  cases Binary32.decode x <;>
    simp only [Binary32.scaled, beq_iff_eq, reduceCtorEq, Option.some_ne_none] <;> rfl

theorem isNaNSf_iff_bits (x : Binary32.Bits) :
    Binary32.isNaN x = true ↔ 0x7f800000 < x.toNat % 2 ^ 31 := by
  rw [isNaNSf_iff_scaled]
  by_cases h : 0x7f800000 < x.toNat % 2 ^ 31
  · simp [h, scaledSf_decode_nan x h]
  · simp [h, scaledSf_decode x (by omega)]

theorem ltSf_eq_false_of_eq (a b : Binary32.Bits) (h : Binary32.eq a b = true) :
    Binary32.lt a b = false := by
  unfold Binary32.eq Binary32.lt at *
  revert h
  cases Binary32.scaled (Binary32.decode a) <;> cases Binary32.scaled (Binary32.decode b) <;> simp
  omega

theorem leSf_iff_lt_or_eq (a b : Binary32.Bits) :
    Binary32.le a b = true ↔ Binary32.lt a b = true ∨ Binary32.eq a b = true := by
  unfold Binary32.le Binary32.lt Binary32.eq
  cases Binary32.scaled (Binary32.decode a) <;> cases Binary32.scaled (Binary32.decode b) <;>
    simp <;> omega

theorem cmpSfLe_eq_cmpSfGtGe (a b : BitVec 64) (ha : (f32Arg a).toNat % 2 ^ 31 ≤ 0x7f800000)
    (hb : (f32Arg b).toNat % 2 ^ 31 ≤ 0x7f800000) : cmpSfLe a b = cmpSfGtGe a b := by
  have h1 : ¬ 0x7f800000#64 < a &&& 0x7fffffff#64 := by rw [nanSf_bits_iff]; omega
  have h2 : ¬ 0x7f800000#64 < b &&& 0x7fffffff#64 := by rw [nanSf_bits_iff]; omega
  unfold cmpSfLe cmpSfGtGe
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

theorem leResultSf_eq_cmp3 (a b : Binary32.Bits) (ha : a.toNat % 2 ^ 31 ≤ 0x7f800000)
    (hb : b.toNat % 2 ^ 31 ≤ 0x7f800000) : leResultSf a b = cmp3 (keySf a) (keySf b) := by
  unfold leResultSf cmp3
  simp only [Binary32.lt, Binary32.eq, scaledSf_decode a ha, scaledSf_decode b hb,
    decide_eq_true_eq]
  rfl

theorem leResultSf_nan (a b : Binary32.Bits)
    (h : Binary32.scaled (Binary32.decode a) = none ∨ Binary32.scaled (Binary32.decode b) = none) :
    leResultSf a b = 1 := by
  unfold leResultSf Binary32.lt Binary32.eq
  rcases h with h | h <;> simp [h] <;> split <;> simp_all

/-- The bytecode's value is compiler-builtins' (`leResultSf` of the low halves). -/
theorem cmpSfLe_eq_leResultSf (a b : BitVec 64) :
    cmpSfLe a b = leResultSf (f32Arg a) (f32Arg b) := by
  by_cases ha : 0x7f800000 < (f32Arg a).toNat % 2 ^ 31
  · rw [leResultSf_nan _ _ (Or.inl (scaledSf_decode_nan _ ha))]
    unfold cmpSfLe
    rw [ite_eq_left ((nanSf_bits_iff a).2 ha)]
  by_cases hb : 0x7f800000 < (f32Arg b).toNat % 2 ^ 31
  · rw [leResultSf_nan _ _ (Or.inr (scaledSf_decode_nan _ hb))]
    unfold cmpSfLe
    rw [ite_eq_right (by rw [nanSf_bits_iff]; exact ha), ite_eq_left ((nanSf_bits_iff b).2 hb)]
  rw [cmpSfLe_eq_cmpSfGtGe a b (by omega) (by omega), cmpSfGtGe_eq_cmp3 a b (by omega) (by omega),
    leResultSf_eq_cmp3 _ _ (by omega) (by omega)]

theorem toInt_leResultSf (a b : Binary32.Bits) :
    (leResultSf a b).toInt =
      if Binary32.lt a b then -1 else if Binary32.eq a b then 0 else 1 := by
  unfold leResultSf; split <;> (try split) <;> rfl

theorem lo32_leResultSf (a b : Binary32.Bits) :
    lo32 (leResultSf a b) = if Binary32.lt a b then -1 else if Binary32.eq a b then 0 else 1 := by
  unfold leResultSf lo32; split <;> (try split) <;> rfl

/-- The caller's view (`toInt` or `lo32`) of `leResultSf`. -/
theorem leViewSf {v : Int} (a b : Binary32.Bits)
    (hv : v = if Binary32.lt a b then -1 else if Binary32.eq a b then 0 else 1) :
    (v < 0 ↔ Binary32.lt a b = true) ∧ (v ≤ 0 ↔ Binary32.le a b = true) ∧
      (v = 0 ↔ Binary32.eq a b = true) ∧ (v ≠ 0 ↔ Binary32.eq a b = false) := by
  rw [leSf_iff_lt_or_eq]
  have hx := ltSf_eq_false_of_eq a b
  subst hv
  cases hl : Binary32.lt a b <;> cases he : Binary32.eq a b <;> simp_all

theorem leResultSf_lt (a b : Binary32.Bits) :
    (leResultSf a b).toInt < 0 ↔ Binary32.lt a b = true :=
  (leViewSf a b (toInt_leResultSf a b)).1
theorem leResultSf_le (a b : Binary32.Bits) :
    (leResultSf a b).toInt ≤ 0 ↔ Binary32.le a b = true :=
  (leViewSf a b (toInt_leResultSf a b)).2.1
theorem leResultSf_eq (a b : Binary32.Bits) : leResultSf a b = 0 ↔ Binary32.eq a b = true := by
  rw [← (leViewSf a b (toInt_leResultSf a b)).2.2.1, ← BitVec.toInt_inj]; rfl
theorem leResultSf_ne (a b : Binary32.Bits) :
    leResultSf a b ≠ 0 ↔ Binary32.eq a b = false := by
  rw [← (leViewSf a b (toInt_leResultSf a b)).2.2.2, ne_eq, ne_eq, ← BitVec.toInt_inj]; rfl
theorem lo32_leResultSf_lt (a b : Binary32.Bits) :
    lo32 (leResultSf a b) < 0 ↔ Binary32.lt a b = true :=
  (leViewSf a b (lo32_leResultSf a b)).1
theorem lo32_leResultSf_le (a b : Binary32.Bits) :
    lo32 (leResultSf a b) ≤ 0 ↔ Binary32.le a b = true :=
  (leViewSf a b (lo32_leResultSf a b)).2.1
theorem lo32_leResultSf_eq (a b : Binary32.Bits) :
    lo32 (leResultSf a b) = 0 ↔ Binary32.eq a b = true :=
  (leViewSf a b (lo32_leResultSf a b)).2.2.1
theorem lo32_leResultSf_ne (a b : Binary32.Bits) :
    lo32 (leResultSf a b) ≠ 0 ↔ Binary32.eq a b = false :=
  (leViewSf a b (lo32_leResultSf a b)).2.2.2

/-! ## `__unordsf2` -/

/-- The bytecode's value is compiler-builtins' (`unordResultSf` of the low halves). -/
theorem unordSfBits_eq_unordResultSf (a b : BitVec 64) :
    unordSfBits a b = unordResultSf (f32Arg a) (f32Arg b) := by
  unfold unordSfBits unordResultSf Binary32.unord
  by_cases ha : 0x7f800000 < (f32Arg a).toNat % 2 ^ 31 <;>
    by_cases hb : 0x7f800000 < (f32Arg b).toNat % 2 ^ 31 <;>
    simp [nanSf_bits_iff, isNaNSf_iff_bits, ha, hb]

theorem unordResultSf_ne (a b : Binary32.Bits) :
    unordResultSf a b ≠ 0 ↔ Binary32.unord a b = true := by
  unfold unordResultSf; split <;> simp_all

theorem lo32_unordResultSf_ne (a b : Binary32.Bits) :
    lo32 (unordResultSf a b) ≠ 0 ↔ Binary32.unord a b = true := by
  unfold unordResultSf lo32; split <;> simp_all <;> decide

end Builtins.Float
