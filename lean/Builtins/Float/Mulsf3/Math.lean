import Builtins.Float.Mulsf3.Fin
import Builtins.Float.Mulsf3.Bits
import Builtins.Float.Extendsfdf2Math
import Ieee754.Binary32.QNaN

/-!
# `__mulsf3`, layer 2: the transcription is `Binary32.mul`

`mulsf3Impl_agrees`: for all registers `a`, `b`, `mulsf3Impl a b` is zero-extended and its
low half agrees with `Binary32.mul` of the operands' low halves, any quiet NaN for a NaN
(`Binary32.AgreesQNaN`). A pure statement about the reference model, with no reference to
the bytecode:

* the fields of an operand as `Nat` arithmetic on its low half `(f32Arg a).toNat`
  (`mulsf_toNat_e`, `mulsf_toNat_m`, `mulsf_toNat_f`, `mulsf_sign`);
* `mulsf_prod`: the 48-bit product of two 24-bit significands, `t = p >> 47`, and the
  normalized `(p << 1) >> t`, which the model's `roundExact` sees as the same value
  (`mulsf_roundExact_mul_pow`);
* `mulsfNorm_spec`: the binary search shifts a subnormal fraction `m` up by `k` into
  `[2^23, 2^24)` and subtracts `k` from the exponent sum;
* then by the operands' classes: two normal operands (`mulsfFin_hot`), a subnormal one
  (`mulsfFin_sub`; two subnormal operands round to `±0` on both sides, `mulsf_round_tiny`),
  and the special values (NaN, `∞ · 0`, `±∞`, `±0`).
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE)

/-! ## The fields of an operand -/

theorem mulsf_toNat_e (a : BitVec 64) :
    ((a >>> 23) &&& 0xff#64).toNat = (f32Arg a).toNat % 2 ^ 31 / 2 ^ 23 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (0xff#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, toNat_f32Arg]
  omega

theorem mulsf_toNat_m (a : BitVec 64) :
    (a &&& 0x7fffff#64).toNat = (f32Arg a).toNat % 2 ^ 31 % 2 ^ 23 := by
  rw [BitVec.toNat_and, show (0x7fffff#64).toNat = 2 ^ 23 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, toNat_f32Arg]
  omega

theorem mulsf_toNat_f (a : BitVec 64) :
    (a &&& 0x7f800000#64).toNat = (f32Arg a).toNat % 2 ^ 31 / 2 ^ 23 * 2 ^ 23 := by
  have h := mulsf_toNat_field a
  rw [h, toNat_f32Arg]
  omega

theorem mulsf_toNat_sig (a : BitVec 64) :
    ((a &&& 0x7fffff#64) ||| 0x800000#64).toNat = 2 ^ 23 + (f32Arg a).toNat % 2 ^ 31 % 2 ^ 23 := by
  rw [BitVec.toNat_or, mulsf_toNat_m, show (0x800000#64).toNat = 2 ^ 23 * 1 from rfl, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

/-- The sign register is `signBit` of the product's sign. -/
theorem mulsf_sign (a b : BitVec 64) :
    MulsfSign (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b))
      ((b ^^^ a) &&& 0x80000000#64) := by
  unfold MulsfSign
  rw [BitVec.toNat_and, show (0x80000000#64).toNat = 2 ^ 31 from rfl, and_two_pow_eq,
    BitVec.toNat_xor]
  have ha := a.isLt
  have hb := b.isLt
  have e : (b.toNat ^^^ a.toNat) / 2 ^ 31 % 2 = (b.toNat / 2 ^ 31 % 2 + a.toNat / 2 ^ 31 % 2) % 2 := by
    have h1 := Nat.testBit_xor b.toNat a.toNat 31
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq] at h1
    have hx : (b.toNat ^^^ a.toNat) / 2 ^ 31 % 2 < 2 := Nat.mod_lt _ (by decide)
    have hy : b.toNat / 2 ^ 31 % 2 < 2 := Nat.mod_lt _ (by decide)
    have hz : a.toNat / 2 ^ 31 % 2 < 2 := Nat.mod_lt _ (by decide)
    revert h1 hx hy hz
    generalize (b.toNat ^^^ a.toNat) / 2 ^ 31 % 2 = x
    generalize b.toNat / 2 ^ 31 % 2 = y
    generalize a.toNat / 2 ^ 31 % 2 = z
    intro h1 hx hy hz
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;>
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl <;> simp_all
  rw [e]
  unfold Binary32.signBit Binary32.sign
  rw [toNat_f32Arg, toNat_f32Arg]
  by_cases h1 : 2 ^ 31 ≤ a.toNat % 2 ^ 32 <;> by_cases h2 : 2 ^ 31 ≤ b.toNat % 2 ^ 32 <;>
    simp [h1, h2] <;> omega

/-! ## The significand product -/

/-- The product `p = x · y` of two 24-bit significands, its top bit `t = p >> 47` and the
normalized `(p << 1) >> t = X · Y · 2^(1 - t)` in `[2^47, 2^48)`. -/
theorem mulsf_prod (x y : BitVec 64) (hx1 : 2 ^ 23 ≤ x.toNat) (hx2 : x.toNat < 2 ^ 24)
    (hy1 : 2 ^ 23 ≤ y.toNat) (hy2 : y.toNat < 2 ^ 24) :
    ∃ t : Nat, t ≤ 1 ∧ ((x * y) >>> 47).toNat = t ∧
      (Muldf3.shr ((x * y) <<< 1) ((x * y) >>> 47)).toNat = x.toNat * y.toNat * 2 ^ (1 - t) ∧
      2 ^ 47 ≤ x.toNat * y.toNat * 2 ^ (1 - t) ∧ x.toNat * y.toNat * 2 ^ (1 - t) < 2 ^ 48 := by
  have l1 : 2 ^ 23 * 2 ^ 23 ≤ x.toNat * y.toNat := Nat.mul_le_mul hx1 hy1
  have l2 : x.toNat * y.toNat < 2 ^ 24 * 2 ^ 24 :=
    Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hx2) hy2 (by omega)
  have hp : (x * y).toNat = x.toNat * y.toNat := by
    rw [BitVec.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  generalize x.toNat * y.toNat = P at *
  have ht : ((x * y) >>> 47).toNat = P / 2 ^ 47 := by
    rw [BitVec.toNat_ushiftRight, hp, Nat.shiftRight_eq_div_pow]
  refine ⟨P / 2 ^ 47, by omega, ht, ?_⟩
  rw [mulsf_toNat_shr, ht, BitVec.toNat_shiftLeft, hp, Nat.shiftLeft_eq,
    show P / 2 ^ 47 % 64 = P / 2 ^ 47 by omega]
  rcases (show P / 2 ^ 47 = 0 ∨ P / 2 ^ 47 = 1 by omega) with h | h <;> rw [h] <;> simp <;> omega

/-! ## The binary search -/

/-- The step by 8 of the binary search: from `[2^8, 2^24)` into `[2^16, 2^24)`. -/
theorem mulsf_step8 (v e : BitVec 64) (X : Int) (hv1 : 2 ^ 8 ≤ v.toNat) (hv2 : v.toNat < 2 ^ 24)
    (he : (e.toNat : Int) = X % 2 ^ 64) :
    ∃ i : Nat, (mulsfStep 0xffff#64 8 0xfffffffffffffff8#64 (v, e)).1.toNat = v.toNat * 2 ^ i ∧
      ((mulsfStep 0xffff#64 8 0xfffffffffffffff8#64 (v, e)).2.toNat : Int) = (X - i) % 2 ^ 64 ∧
      2 ^ 16 ≤ (mulsfStep 0xffff#64 8 0xfffffffffffffff8#64 (v, e)).1.toNat ∧
      (mulsfStep 0xffff#64 8 0xfffffffffffffff8#64 (v, e)).1.toNat < 2 ^ 24 := by
  unfold mulsfStep
  have := e.isLt
  by_cases h : 0xffff#64 < v
  · rw [ite_eq_left h]
    rw [BitVec.lt_def, show (0xffff#64).toNat = 65535 from rfl] at h
    exact ⟨0, by simp, by simp [he], by show 2 ^ 16 ≤ v.toNat; omega, by show v.toNat < 2 ^ 24; omega⟩
  · rw [ite_eq_right h]
    rw [BitVec.lt_def, show (0xffff#64).toNat = 65535 from rfl] at h
    have hs : (v <<< 8).toNat = v.toNat * 2 ^ 8 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine ⟨8, hs, ?_, by show 2 ^ 16 ≤ (v <<< 8).toNat; rw [hs]; omega,
      by show (v <<< 8).toNat < 2 ^ 24; rw [hs]; omega⟩
    show ((e + 0xfffffffffffffff8#64).toNat : Int) = (X - (8 : Nat)) % 2 ^ 64
    rw [BitVec.toNat_add, show (0xfffffffffffffff8#64).toNat = 2 ^ 64 - 8 from rfl]
    omega

/-- The step by 4 of the binary search: from `[2^16, 2^24)` into `[2^20, 2^24)`. -/
theorem mulsf_step4 (v e : BitVec 64) (X : Int) (hv1 : 2 ^ 16 ≤ v.toNat) (hv2 : v.toNat < 2 ^ 24)
    (he : (e.toNat : Int) = X % 2 ^ 64) :
    ∃ i : Nat, (mulsfStep 0xfffff#64 4 0xfffffffffffffffc#64 (v, e)).1.toNat = v.toNat * 2 ^ i ∧
      ((mulsfStep 0xfffff#64 4 0xfffffffffffffffc#64 (v, e)).2.toNat : Int) = (X - i) % 2 ^ 64 ∧
      2 ^ 20 ≤ (mulsfStep 0xfffff#64 4 0xfffffffffffffffc#64 (v, e)).1.toNat ∧
      (mulsfStep 0xfffff#64 4 0xfffffffffffffffc#64 (v, e)).1.toNat < 2 ^ 24 := by
  unfold mulsfStep
  have := e.isLt
  by_cases h : 0xfffff#64 < v
  · rw [ite_eq_left h]
    rw [BitVec.lt_def, show (0xfffff#64).toNat = 1048575 from rfl] at h
    exact ⟨0, by simp, by simp [he], by show 2 ^ 20 ≤ v.toNat; omega, by show v.toNat < 2 ^ 24; omega⟩
  · rw [ite_eq_right h]
    rw [BitVec.lt_def, show (0xfffff#64).toNat = 1048575 from rfl] at h
    have hs : (v <<< 4).toNat = v.toNat * 2 ^ 4 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine ⟨4, hs, ?_, by show 2 ^ 20 ≤ (v <<< 4).toNat; rw [hs]; omega,
      by show (v <<< 4).toNat < 2 ^ 24; rw [hs]; omega⟩
    show ((e + 0xfffffffffffffffc#64).toNat : Int) = (X - (4 : Nat)) % 2 ^ 64
    rw [BitVec.toNat_add, show (0xfffffffffffffffc#64).toNat = 2 ^ 64 - 4 from rfl]
    omega

/-- The step by 2 of the binary search: from `[2^20, 2^24)` into `[2^22, 2^24)`. -/
theorem mulsf_step2 (v e : BitVec 64) (X : Int) (hv1 : 2 ^ 20 ≤ v.toNat) (hv2 : v.toNat < 2 ^ 24)
    (he : (e.toNat : Int) = X % 2 ^ 64) :
    ∃ i : Nat, (mulsfStep 0x3fffff#64 2 0xfffffffffffffffe#64 (v, e)).1.toNat = v.toNat * 2 ^ i ∧
      ((mulsfStep 0x3fffff#64 2 0xfffffffffffffffe#64 (v, e)).2.toNat : Int) = (X - i) % 2 ^ 64 ∧
      2 ^ 22 ≤ (mulsfStep 0x3fffff#64 2 0xfffffffffffffffe#64 (v, e)).1.toNat ∧
      (mulsfStep 0x3fffff#64 2 0xfffffffffffffffe#64 (v, e)).1.toNat < 2 ^ 24 := by
  unfold mulsfStep
  have := e.isLt
  by_cases h : 0x3fffff#64 < v
  · rw [ite_eq_left h]
    rw [BitVec.lt_def, show (0x3fffff#64).toNat = 4194303 from rfl] at h
    exact ⟨0, by simp, by simp [he], by show 2 ^ 22 ≤ v.toNat; omega, by show v.toNat < 2 ^ 24; omega⟩
  · rw [ite_eq_right h]
    rw [BitVec.lt_def, show (0x3fffff#64).toNat = 4194303 from rfl] at h
    have hs : (v <<< 2).toNat = v.toNat * 2 ^ 2 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine ⟨2, hs, ?_, by show 2 ^ 22 ≤ (v <<< 2).toNat; rw [hs]; omega,
      by show (v <<< 2).toNat < 2 ^ 24; rw [hs]; omega⟩
    show ((e + 0xfffffffffffffffe#64).toNat : Int) = (X - (2 : Nat)) % 2 ^ 64
    rw [BitVec.toNat_add, show (0xfffffffffffffffe#64).toNat = 2 ^ 64 - 2 from rfl]
    omega

/-- The step by 1 of the binary search: from `[2^22, 2^24)` into `[2^23, 2^24)`. -/
theorem mulsf_step1 (v e : BitVec 64) (X : Int) (hv1 : 2 ^ 22 ≤ v.toNat) (hv2 : v.toNat < 2 ^ 24)
    (he : (e.toNat : Int) = X % 2 ^ 64) :
    ∃ i : Nat, (mulsfStep 0x7fffff#64 1 0xffffffffffffffff#64 (v, e)).1.toNat = v.toNat * 2 ^ i ∧
      ((mulsfStep 0x7fffff#64 1 0xffffffffffffffff#64 (v, e)).2.toNat : Int) = (X - i) % 2 ^ 64 ∧
      2 ^ 23 ≤ (mulsfStep 0x7fffff#64 1 0xffffffffffffffff#64 (v, e)).1.toNat ∧
      (mulsfStep 0x7fffff#64 1 0xffffffffffffffff#64 (v, e)).1.toNat < 2 ^ 24 := by
  unfold mulsfStep
  have := e.isLt
  by_cases h : 0x7fffff#64 < v
  · rw [ite_eq_left h]
    rw [BitVec.lt_def, show (0x7fffff#64).toNat = 8388607 from rfl] at h
    exact ⟨0, by simp, by simp [he], by show 2 ^ 23 ≤ v.toNat; omega, by show v.toNat < 2 ^ 24; omega⟩
  · rw [ite_eq_right h]
    rw [BitVec.lt_def, show (0x7fffff#64).toNat = 8388607 from rfl] at h
    have hs : (v <<< 1).toNat = v.toNat * 2 ^ 1 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine ⟨1, hs, ?_, by show 2 ^ 23 ≤ (v <<< 1).toNat; rw [hs]; omega,
      by show (v <<< 1).toNat < 2 ^ 24; rw [hs]; omega⟩
    show ((e + 0xffffffffffffffff#64).toNat : Int) = (X - (1 : Nat)) % 2 ^ 64
    rw [BitVec.toNat_add, show (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 from rfl]
    omega

/-- The binary search (`mulsfNorm`, `e + 99 .. e + 116`): a fraction `0 < m < 2^23`
shifted up by `k` into `[2^23, 2^24)`, and `k` subtracted from `es0 - 1`. -/
theorem mulsfNorm_spec (m es0 : BitVec 64) (h1 : 0 < m.toNat) (h2 : m.toNat < 2 ^ 23) :
    ∃ k : Nat, k ≤ 23 ∧
      (mulsfNorm m es0 (es0 + 0xffffffffffffffff#64)).1.toNat = m.toNat * 2 ^ k ∧
      ((mulsfNorm m es0 (es0 + 0xffffffffffffffff#64)).2.toNat : Int) =
        ((es0.toNat : Int) - 1 - k) % 2 ^ 64 ∧
      2 ^ 23 ≤ m.toNat * 2 ^ k ∧ m.toNat * 2 ^ k < 2 ^ 24 := by
  have hes := es0.isLt
  -- the first step, by 16
  obtain ⟨i0, v0, e0, hv0, he0, h0a, h0b, hdef⟩ : ∃ (i0 : Nat) (v0 e0 : BitVec 64), v0.toNat = m.toNat * 2 ^ i0 ∧
      (e0.toNat : Int) = ((es0.toNat : Int) - 1 - i0) % 2 ^ 64 ∧ 2 ^ 8 ≤ v0.toNat ∧
      v0.toNat < 2 ^ 24 ∧
      (if 0xff#64 < m then (m, es0 + 0xffffffffffffffff#64)
        else (m <<< 16, es0 + 0xffffffffffffffef#64)) = (v0, e0) := by
    by_cases h : 0xff#64 < m
    · refine ⟨0, m, es0 + 0xffffffffffffffff#64, by simp, ?_, ?_, by omega, by rw [ite_eq_left h]⟩
      · rw [BitVec.toNat_add, show (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 from rfl]
        omega
      · rw [BitVec.lt_def, show (0xff#64).toNat = 255 from rfl] at h; omega
    · have h' := h
      rw [BitVec.lt_def, show (0xff#64).toNat = 255 from rfl] at h'
      have hs : (m <<< 16).toNat = m.toNat * 2 ^ 16 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
      refine ⟨16, m <<< 16, es0 + 0xffffffffffffffef#64, hs, ?_, by omega, by omega,
        by rw [ite_eq_right h]⟩
      rw [BitVec.toNat_add, show (0xffffffffffffffef#64).toNat = 2 ^ 64 - 17 from rfl]
      omega
  unfold mulsfNorm
  rw [hdef]
  obtain ⟨i1, hv1, he1, h1a, h1b⟩ := mulsf_step8 v0 e0 _ h0a h0b he0
  generalize mulsfStep 0xffff#64 8 0xfffffffffffffff8#64 (v0, e0) = r1 at *
  obtain ⟨i2, hv2, he2, h2a, h2b⟩ := mulsf_step4 r1.1 r1.2 _ (by omega) h1b he1
  rw [show (r1.1, r1.2) = r1 from rfl] at hv2 he2 h2a h2b
  generalize mulsfStep 0xfffff#64 4 0xfffffffffffffffc#64 r1 = r2 at *
  obtain ⟨i3, hv3, he3, h3a, h3b⟩ := mulsf_step2 r2.1 r2.2 _ (by omega) h2b he2
  rw [show (r2.1, r2.2) = r2 from rfl] at hv3 he3 h3a h3b
  generalize mulsfStep 0x3fffff#64 2 0xfffffffffffffffe#64 r2 = r3 at *
  obtain ⟨i4, hv4, he4, h4a, h4b⟩ := mulsf_step1 r3.1 r3.2 _ (by omega) h3b he3
  rw [show (r3.1, r3.2) = r3 from rfl] at hv4 he4 h4a h4b
  generalize mulsfStep 0x7fffff#64 1 0xffffffffffffffff#64 r3 = r4 at *
  have hk : r4.1.toNat = m.toNat * 2 ^ (i0 + i1 + i2 + i3 + i4) := by
    rw [hv4, hv3, hv2, hv1, hv0, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add]
    simp only [Nat.mul_assoc]
  refine ⟨i0 + i1 + i2 + i3 + i4, ?_, hk, ?_, by rw [← hk]; exact h4a, by rw [← hk]; exact h4b⟩
  · have : 2 ^ (i0 + i1 + i2 + i3 + i4) < 2 ^ 24 := by
      have := Nat.mul_le_mul_right (2 ^ (i0 + i1 + i2 + i3 + i4)) (show 1 ≤ m.toNat by omega)
      rw [← hk] at this; omega
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by decide)).1 this
    omega
  · rw [he4]; omega

/-! ## Two normal operands -/

/-- Two normal operands (`mulsfHot`, `e + 10 .. e + 39` and `e + 58 .. e + 79`). -/
theorem mulsfHot_agrees (a b : BitVec 64)
    (ha1 : 2 ^ 23 ≤ (f32Arg a).toNat % 2 ^ 31) (ha2 : (f32Arg a).toNat % 2 ^ 31 < 0x7f800000)
    (hb1 : 2 ^ 23 ≤ (f32Arg b).toNat % 2 ^ 31) (hb2 : (f32Arg b).toNat % 2 ^ 31 < 0x7f800000) :
    (mulsfHot a b).toNat < 2 ^ 32 ∧
      f32Arg (mulsfHot a b) = Binary32.mul (f32Arg a) (f32Arg b) ∧
      Binary32.isNaN (f32Arg (mulsfHot a b)) = false := by
  unfold mulsfHot
  have hx := mulsf_toNat_sig b
  have hy := mulsf_toNat_sig a
  have m1 := Nat.mod_lt ((f32Arg a).toNat % 2 ^ 31) (show 0 < 2 ^ 23 by decide)
  have m2 := Nat.mod_lt ((f32Arg b).toNat % 2 ^ 31) (show 0 < 2 ^ 23 by decide)
  obtain ⟨t, ht1, ht, hpn, hpn1, hpn2⟩ := mulsf_prod ((b &&& 0x7fffff#64) ||| 0x800000#64)
    ((a &&& 0x7fffff#64) ||| 0x800000#64) (by omega) (by omega) (by omega) (by omega)
  have hea := mulsf_toNat_e a
  have heb := mulsf_toNat_e b
  generalize hEa : (f32Arg a).toNat % 2 ^ 31 / 2 ^ 23 = ea at hea
  generalize hEb : (f32Arg b).toNat % 2 ^ 31 / 2 ^ 23 = eb at heb
  have hea1 : 1 ≤ ea := by omega
  have heb1 : 1 ≤ eb := by omega
  have hea2 : ea ≤ 254 := by omega
  have heb2 : eb ≤ 254 := by omega
  have hE : (((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64 +
      (((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64) +
      (((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64)) >>> 47).toNat =
      (eb - 1) + (ea - 1) + t := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hea, heb, ht,
      show (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 from rfl]
    omega
  generalize hP : ((b &&& 0x7fffff#64) ||| 0x800000#64) * ((a &&& 0x7fffff#64) ||| 0x800000#64) = P
    at hE hpn ht
  have hp1 : 2 ^ 47 ≤ (Muldf3.shr (P <<< 1) (P >>> 47)).toNat := by rw [hpn]; exact hpn1
  have hp2 : (Muldf3.shr (P <<< 1) (P >>> 47)).toNat < 2 ^ 48 := by rw [hpn]; exact hpn2
  have hfin := mulsfFin_hot _ _ (Muldf3.shr (P <<< 1) (P >>> 47))
    ((b ^^^ a) &&& 0x80000000#64) _ hE (by omega) hp1 hp2 (mulsf_sign a b)
  refine ⟨hfin.1, ?_, hfin.2.2⟩
  rw [hfin.2.1, hpn, hx, hy]
  unfold Binary32.mul
  rw [decodeSf_normal _ ha1 ha2, decodeSf_normal _ hb1 hb2]
  simp only
  rw [hEa, hEb, Nat.mul_comm (2 ^ 23 + (f32Arg b).toNat % 2 ^ 31 % 2 ^ 23),
    show ((eb - 1 + (ea - 1) + t : Nat) : Int) - 299 =
      ((ea : Int) - 150 + ((eb : Int) - 150)) - ((1 - t : Nat) : Int) by omega,
    mulsf_roundExact_mul_pow]

/-! ## A subnormal operand -/

/-- From `e + 99`: the subnormal operand's fraction `0 < M < 2^23` (`m0`), the other
operand's significand `O` (`(o0 & 0x7fffff) | 2^23`), the exponent fields' sum `eo` (the
other operand's biased exponent, or `0`). The result rounds `M · O · 2^(eo - 299)`. -/
theorem mulsf_subn_core (sg : Bool) (m0 o0 es0 sign : BitVec 64) (M O eo : Nat)
    (hm : m0.toNat = M) (hM1 : 0 < M) (hM2 : M < 2 ^ 23)
    (ho : ((o0 &&& 0x7fffff#64) ||| 0x800000#64).toNat = O) (hO1 : 2 ^ 23 ≤ O) (hO2 : O < 2 ^ 24)
    (hes : es0.toNat = eo) (heo : eo ≤ 254) (hs : MulsfSign sg sign) :
    (mulsfFrom99 m0 es0 (es0 + 0xffffffffffffffff#64) o0 sign).toNat < 2 ^ 32 ∧
      f32Arg (mulsfFrom99 m0 es0 (es0 + 0xffffffffffffffff#64) o0 sign) =
        Binary32.roundExact sg (M * O) ((eo : Int) - 299) ∧
      Binary32.isNaN (f32Arg (mulsfFrom99 m0 es0 (es0 + 0xffffffffffffffff#64) o0 sign)) =
        false := by
  obtain ⟨k, hk, hv, he, hk1, hk2⟩ := mulsfNorm_spec m0 es0 (by omega) (by omega)
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; rw [hm] at hk1; simp at hk1; omega
    · exact h
  unfold mulsfFrom99
  generalize mulsfNorm m0 es0 (es0 + 0xffffffffffffffff#64) = r at hv he
  rw [hm] at hv hk1 hk2
  unfold mulsfFrom117
  obtain ⟨t, ht1, ht, hpn, hpn1, hpn2⟩ := mulsf_prod r.1 ((o0 &&& 0x7fffff#64) ||| 0x800000#64)
    (by omega) (by omega) (by omega) (by omega)
  rw [hv, ho] at hpn hpn1 hpn2
  generalize hP : r.1 * ((o0 &&& 0x7fffff#64) ||| 0x800000#64) = P at ht hpn
  have hE : (((P >>> 47) + r.2).toNat : Int) = ((t : Int) + eo - 1 - k) % 2 ^ 64 := by
    rw [BitVec.toNat_add, ht]
    have := r.2.isLt
    rw [hes] at he
    omega
  have hp1 : 2 ^ 47 ≤ (Muldf3.shr (P <<< 1) (P >>> 47)).toNat := by rw [hpn]; exact hpn1
  have hp2 : (Muldf3.shr (P <<< 1) (P >>> 47)).toNat < 2 ^ 48 := by rw [hpn]; exact hpn2
  have hfin := mulsfFin_sub sg _ (Muldf3.shr (P <<< 1) (P >>> 47)) sign _ hE (by omega) (by omega)
    hp1 hp2 hs
  refine ⟨hfin.1, ?_, hfin.2.2⟩
  rw [hfin.2.1, hpn, Nat.mul_assoc M, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc, Nat.mul_assoc (M * O),
    ← Nat.pow_add,
    show (t : Int) + eo - 1 - k - 299 = ((eo : Int) - 299) - ((k + (1 - t) : Nat) : Int) by omega,
    mulsf_roundExact_mul_pow]

/-- `a` subnormal, `b` normal: `M = |a|`, `O` the significand of `b`. -/
theorem mulsfSubn_sub_normal (a b : BitVec 64)
    (ha1 : 0 < (f32Arg a).toNat % 2 ^ 31) (ha2 : (f32Arg a).toNat % 2 ^ 31 < 2 ^ 23)
    (hb1 : 2 ^ 23 ≤ (f32Arg b).toNat % 2 ^ 31) (hb2 : (f32Arg b).toNat % 2 ^ 31 < 0x7f800000) :
    (mulsfSubn a b).toNat < 2 ^ 32 ∧
      f32Arg (mulsfSubn a b) = Binary32.mul (f32Arg a) (f32Arg b) ∧
      Binary32.isNaN (f32Arg (mulsfSubn a b)) = false := by
  have hfa : a &&& 0x7f800000#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [mulsf_toNat_f]; simp; omega
  have hfb := mulsf_toNat_f b
  unfold mulsfSubn
  rw [ite_eq_left hfa, ite_eq_left hfa, hfa]
  have h := mulsf_subn_core (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b))
    (a &&& 0x7fffff#64) b (((b &&& 0x7f800000#64) + 0#64) >>> 23) ((b ^^^ a) &&& 0x80000000#64)
    ((f32Arg a).toNat % 2 ^ 31) (2 ^ 23 + (f32Arg b).toNat % 2 ^ 31 % 2 ^ 23)
    ((f32Arg b).toNat % 2 ^ 31 / 2 ^ 23) (by rw [mulsf_toNat_m]; omega) ha1 ha2
    (mulsf_toNat_sig b) (by omega) (by omega)
    (by rw [BitVec.toNat_ushiftRight, BitVec.add_zero, hfb, Nat.shiftRight_eq_div_pow]; omega)
    (by omega) (mulsf_sign a b)
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  unfold Binary32.mul
  rw [decodeSf_sub _ ha1 ha2, decodeSf_normal _ hb1 hb2]
  simp only
  congr 1
  omega

/-- `a` normal, `b` subnormal: `M = |b|`, `O` the significand of `a`. -/
theorem mulsfSubn_normal_sub (a b : BitVec 64)
    (ha1 : 2 ^ 23 ≤ (f32Arg a).toNat % 2 ^ 31) (ha2 : (f32Arg a).toNat % 2 ^ 31 < 0x7f800000)
    (hb1 : 0 < (f32Arg b).toNat % 2 ^ 31) (hb2 : (f32Arg b).toNat % 2 ^ 31 < 2 ^ 23) :
    (mulsfSubn a b).toNat < 2 ^ 32 ∧
      f32Arg (mulsfSubn a b) = Binary32.mul (f32Arg a) (f32Arg b) ∧
      Binary32.isNaN (f32Arg (mulsfSubn a b)) = false := by
  have hfa := mulsf_toNat_f a
  have hfa' : ¬ a &&& 0x7f800000#64 = 0#64 := by
    intro h; have := congrArg BitVec.toNat h; rw [hfa] at this; simp at this; omega
  have hfb : b &&& 0x7f800000#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [mulsf_toNat_f]; simp; omega
  unfold mulsfSubn
  rw [ite_eq_right hfa', ite_eq_right hfa', hfb, BitVec.zero_add]
  have h := mulsf_subn_core (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b))
    (b &&& 0x7fffff#64) a ((a &&& 0x7f800000#64) >>> 23) ((b ^^^ a) &&& 0x80000000#64)
    ((f32Arg b).toNat % 2 ^ 31) (2 ^ 23 + (f32Arg a).toNat % 2 ^ 31 % 2 ^ 23)
    ((f32Arg a).toNat % 2 ^ 31 / 2 ^ 23) (by rw [mulsf_toNat_m]; omega) hb1 hb2
    (mulsf_toNat_sig a) (by omega) (by omega)
    (by rw [BitVec.toNat_ushiftRight, hfa, Nat.shiftRight_eq_div_pow]; omega)
    (by omega) (mulsf_sign a b)
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  unfold Binary32.mul
  rw [decodeSf_normal _ ha1 ha2, decodeSf_sub _ hb1 hb2]
  simp only
  rw [Nat.mul_comm]
  congr 1
  omega

/-- Both subnormal: both sides round to `±0`. -/
theorem mulsfSubn_sub_sub (a b : BitVec 64)
    (ha1 : 0 < (f32Arg a).toNat % 2 ^ 31) (ha2 : (f32Arg a).toNat % 2 ^ 31 < 2 ^ 23)
    (hb1 : 0 < (f32Arg b).toNat % 2 ^ 31) (hb2 : (f32Arg b).toNat % 2 ^ 31 < 2 ^ 23) :
    (mulsfSubn a b).toNat < 2 ^ 32 ∧
      f32Arg (mulsfSubn a b) = Binary32.mul (f32Arg a) (f32Arg b) ∧
      Binary32.isNaN (f32Arg (mulsfSubn a b)) = false := by
  have hfa : a &&& 0x7f800000#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [mulsf_toNat_f]; simp; omega
  have hfb : b &&& 0x7f800000#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [mulsf_toNat_f]; simp; omega
  unfold mulsfSubn
  rw [ite_eq_left hfa, ite_eq_left hfa, hfa, hfb]
  have h := mulsf_subn_core (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b))
    (a &&& 0x7fffff#64) b ((0#64 + 0#64) >>> 23) ((b ^^^ a) &&& 0x80000000#64)
    ((f32Arg a).toNat % 2 ^ 31) (2 ^ 23 + (f32Arg b).toNat % 2 ^ 31 % 2 ^ 23) 0
    (by rw [mulsf_toNat_m]; omega) ha1 ha2 (mulsf_toNat_sig b) (by omega) (by omega)
    (by decide) (by omega) (mulsf_sign a b)
  refine ⟨h.1, ?_, h.2.2⟩
  rw [h.2.1]
  have l1 : (f32Arg a).toNat % 2 ^ 31 * (2 ^ 23 + (f32Arg b).toNat % 2 ^ 31 % 2 ^ 23) < 2 ^ 47 := by
    have := Nat.mul_lt_mul_of_lt_of_le ha2
      (show 2 ^ 23 + (f32Arg b).toNat % 2 ^ 31 % 2 ^ 23 ≤ 2 ^ 24 by omega) (by decide)
    exact Nat.lt_of_lt_of_le this (by decide)
  have l2 : (f32Arg a).toNat % 2 ^ 31 * ((f32Arg b).toNat % 2 ^ 31) < 2 ^ 46 := by
    have := Nat.mul_lt_mul_of_lt_of_le ha2
      (show (f32Arg b).toNat % 2 ^ 31 ≤ 2 ^ 23 by omega) (by decide)
    exact Nat.lt_of_lt_of_le this (by decide)
  rw [mulsf_round_tiny _ _ 47 _ l1 (by omega)]
  unfold Binary32.mul
  rw [decodeSf_sub _ ha1 ha2, decodeSf_sub _ hb1 hb2]
  simp only
  rw [mulsf_round_tiny _ _ 46 _ l2 (by omega)]

/-! ## The classes of the operands -/

/-- The classes of the `f32` in the low half of a register, with its decoded value. -/
theorem mulsf_cls (x : BitVec 64) :
    (0x7f800000 < (f32Arg x).toNat % 2 ^ 31 ∧ Binary32.decode (f32Arg x) = .nan) ∨
    ((f32Arg x).toNat % 2 ^ 31 = 0x7f800000 ∧
      Binary32.decode (f32Arg x) = .inf (Binary32.sign (f32Arg x))) ∨
    ((f32Arg x).toNat % 2 ^ 31 = 0 ∧
      Binary32.decode (f32Arg x) = .zero (Binary32.sign (f32Arg x))) ∨
    (0 < (f32Arg x).toNat % 2 ^ 31 ∧ (f32Arg x).toNat % 2 ^ 31 < 2 ^ 23) ∨
    (2 ^ 23 ≤ (f32Arg x).toNat % 2 ^ 31 ∧ (f32Arg x).toNat % 2 ^ 31 < 0x7f800000) := by
  by_cases h1 : 0x7f800000 < (f32Arg x).toNat % 2 ^ 31
  · exact Or.inl ⟨h1, decodeSf_nan _ h1⟩
  by_cases h2 : (f32Arg x).toNat % 2 ^ 31 = 0x7f800000
  · exact Or.inr (Or.inl ⟨h2, decodeSf_inf _ h2⟩)
  by_cases h3 : (f32Arg x).toNat % 2 ^ 31 = 0
  · exact Or.inr (Or.inr (Or.inl ⟨h3, decodeSf_zero _ h3⟩))
  by_cases h4 : (f32Arg x).toNat % 2 ^ 31 < 2 ^ 23
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))

theorem mulsf_c (x : BitVec 64) :
    (0xfd#64 < ((x >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64) ↔
      ((f32Arg x).toNat % 2 ^ 31 / 2 ^ 23 = 0 ∨ (f32Arg x).toNat % 2 ^ 31 / 2 ^ 23 = 255) := by
  rw [BitVec.lt_def, BitVec.toNat_add, mulsf_toNat_e,
    show (0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 from rfl, show (0xfd#64).toNat = 253 from rfl]
  have := (f32Arg x).isLt
  omega

theorem mulsf_cinf (x : BitVec 64) :
    (x &&& 0x7fffffff#64 = 0x7f800000#64) ↔ (f32Arg x).toNat % 2 ^ 31 = 0x7f800000 := by
  rw [← BitVec.toNat_inj, toNat_and_abs32]; rfl

theorem mulsf_czero (x : BitVec 64) :
    (x &&& 0x7fffffff#64 = 0#64) ↔ (f32Arg x).toNat % 2 ^ 31 = 0 := by
  rw [← BitVec.toNat_inj, toNat_and_abs32]; rfl

/-! ## The results -/

theorem mulsf_res_nan {e : Binary32.Bits} (he : Binary32.isNaN e = true) :
    (0x7fc00000#64).toNat < 2 ^ 32 ∧ Binary32.AgreesQNaN e (f32Arg 0x7fc00000#64) := by
  refine ⟨by decide, ?_⟩
  unfold Binary32.AgreesQNaN
  rw [ite_eq_left he]
  decide

theorem mulsf_res_eq {r : BitVec 64} {e : Binary32.Bits}
    (h : r.toNat < 2 ^ 32 ∧ f32Arg r = e ∧ Binary32.isNaN (f32Arg r) = false) :
    r.toNat < 2 ^ 32 ∧ Binary32.AgreesQNaN e (f32Arg r) := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2.1
  have h3 := h.2.2
  unfold Binary32.AgreesQNaN
  rw [← h2, h3]
  simp

theorem mulsf_res_inf (a b : BitVec 64) :
    (((b ^^^ a) &&& 0x80000000#64) ||| 0x7f800000#64).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.infBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)))
        (f32Arg (((b ^^^ a) &&& 0x80000000#64) ||| 0x7f800000#64)) := by
  have h := mulsf_reg (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b))
    (((b ^^^ a) &&& 0x80000000#64) ||| 0x7f800000#64) (255 * 2 ^ 23) (by decide)
    (by rw [BitVec.or_comm, mulsf_or_sign _ _ _ (by decide) (mulsf_sign a b)]; rfl)
  exact mulsf_res_eq ⟨h.1, by rw [h.2.1]; rfl, h.2.2⟩

theorem mulsf_res_zero (a b : BitVec 64) :
    ((b ^^^ a) &&& 0x80000000#64).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.zeroBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)))
        (f32Arg ((b ^^^ a) &&& 0x80000000#64)) := by
  have h := mulsf_reg (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b))
    ((b ^^^ a) &&& 0x80000000#64) 0 (by decide) (by rw [mulsf_sign a b]; rfl)
  exact mulsf_res_eq ⟨h.1, by rw [h.2.1]; rfl, h.2.2⟩

theorem mulsf_isNaN_nanBits : Binary32.isNaN Binary32.nanBits = true := by
  rw [isNaNSf_iff_bits]; decide

/-- The operands of which one at least is `±0`, subnormal, `±∞` or NaN (`mulsfSpecial`):
one exponent field is `0` or `255`. -/
theorem mulsfSpecial_agrees (a b : BitVec 64)
    (h : ((f32Arg a).toNat % 2 ^ 31 / 2 ^ 23 = 0 ∨ (f32Arg a).toNat % 2 ^ 31 / 2 ^ 23 = 255) ∨
      ((f32Arg b).toNat % 2 ^ 31 / 2 ^ 23 = 0 ∨ (f32Arg b).toNat % 2 ^ 31 / 2 ^ 23 = 255)) :
    (mulsfSpecial a b).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.mul (f32Arg a) (f32Arg b)) (f32Arg (mulsfSpecial a b)) := by
  have hA := (f32Arg a).isLt
  have hB := (f32Arg b).isLt
  unfold mulsfSpecial
  by_cases h1 : 0x7f800000 < (f32Arg a).toNat % 2 ^ 31
  · rw [ite_eq_left ((nanSf_bits_iff a).2 h1)]
    apply mulsf_res_nan
    unfold Binary32.mul; rw [decodeSf_nan _ h1]; exact mulsf_isNaN_nanBits
  rw [ite_eq_right (fun h' => h1 ((nanSf_bits_iff a).1 h'))]
  by_cases h2 : 0x7f800000 < (f32Arg b).toNat % 2 ^ 31
  · rw [ite_eq_left ((nanSf_bits_iff b).2 h2)]
    apply mulsf_res_nan
    unfold Binary32.mul
    rw [decodeSf_nan _ h2]
    rcases mulsf_cls a with ⟨ha, hda⟩ | ⟨ha, hda⟩ | ⟨ha, hda⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · omega
    · rw [hda]; exact mulsf_isNaN_nanBits
    · rw [hda]; exact mulsf_isNaN_nanBits
    · rw [decodeSf_sub _ ha1 ha2]; exact mulsf_isNaN_nanBits
    · rw [decodeSf_normal _ ha1 ha2]; exact mulsf_isNaN_nanBits
  rw [ite_eq_right (fun h' => h2 ((nanSf_bits_iff b).1 h'))]
  by_cases h3 : (f32Arg a).toNat % 2 ^ 31 = 0x7f800000
  · rw [ite_eq_left ((mulsf_cinf a).2 h3)]
    by_cases hb0 : (f32Arg b).toNat % 2 ^ 31 = 0
    · rw [ite_eq_left ((mulsf_czero b).2 hb0)]
      apply mulsf_res_nan
      unfold Binary32.mul; rw [decodeSf_inf _ h3, decodeSf_zero _ hb0]; exact mulsf_isNaN_nanBits
    · rw [ite_eq_right (fun h' => hb0 ((mulsf_czero b).1 h'))]
      have hm : Binary32.mul (f32Arg a) (f32Arg b) =
          Binary32.infBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) := by
        unfold Binary32.mul
        rw [decodeSf_inf _ h3]
        rcases mulsf_cls b with ⟨hb, hdb⟩ | ⟨hb, hdb⟩ | ⟨hb, hdb⟩ | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · omega
        · rw [hdb]
        · omega
        · rw [decodeSf_sub _ hb1 hb2]
        · rw [decodeSf_normal _ hb1 hb2]
      rw [hm]; exact mulsf_res_inf a b
  rw [ite_eq_right (fun h' => h3 ((mulsf_cinf a).1 h'))]
  by_cases h4 : (f32Arg b).toNat % 2 ^ 31 = 0x7f800000
  · rw [ite_eq_left ((mulsf_cinf b).2 h4)]
    by_cases ha0 : (f32Arg a).toNat % 2 ^ 31 = 0
    · rw [ite_eq_left ((mulsf_czero a).2 ha0)]
      apply mulsf_res_nan
      unfold Binary32.mul; rw [decodeSf_zero _ ha0, decodeSf_inf _ h4]; exact mulsf_isNaN_nanBits
    · rw [ite_eq_right (fun h' => ha0 ((mulsf_czero a).1 h'))]
      have hm : Binary32.mul (f32Arg a) (f32Arg b) =
          Binary32.infBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) := by
        unfold Binary32.mul
        rw [decodeSf_inf _ h4]
        rcases (show (f32Arg a).toNat % 2 ^ 31 < 2 ^ 23 ∨ 2 ^ 23 ≤ (f32Arg a).toNat % 2 ^ 31 by
          omega) with ha | ha
        · rw [decodeSf_sub _ (by omega) ha]
        · rw [decodeSf_normal _ ha (by omega)]
      rw [hm]; exact mulsf_res_inf a b
  rw [ite_eq_right (fun h' => h4 ((mulsf_cinf b).1 h'))]
  by_cases h5 : (f32Arg a).toNat % 2 ^ 31 = 0
  · rw [ite_eq_left ((mulsf_czero a).2 h5)]
    have hm : Binary32.mul (f32Arg a) (f32Arg b) =
        Binary32.zeroBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) := by
      unfold Binary32.mul
      rw [decodeSf_zero _ h5]
      rcases (show (f32Arg b).toNat % 2 ^ 31 = 0 ∨ (0 < (f32Arg b).toNat % 2 ^ 31 ∧
          (f32Arg b).toNat % 2 ^ 31 < 2 ^ 23) ∨ 2 ^ 23 ≤ (f32Arg b).toNat % 2 ^ 31 by omega)
        with hb | ⟨hb1, hb2⟩ | hb
      · rw [decodeSf_zero _ hb]
      · rw [decodeSf_sub _ hb1 hb2]
      · rw [decodeSf_normal _ hb (by omega)]
    rw [hm]; exact mulsf_res_zero a b
  rw [ite_eq_right (fun h' => h5 ((mulsf_czero a).1 h'))]
  by_cases h6 : (f32Arg b).toNat % 2 ^ 31 = 0
  · rw [ite_eq_left ((mulsf_czero b).2 h6)]
    have hm : Binary32.mul (f32Arg a) (f32Arg b) =
        Binary32.zeroBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) := by
      unfold Binary32.mul
      rw [decodeSf_zero _ h6]
      rcases (show (f32Arg a).toNat % 2 ^ 31 < 2 ^ 23 ∨ 2 ^ 23 ≤ (f32Arg a).toNat % 2 ^ 31 by
        omega) with ha | ha
      · rw [decodeSf_sub _ (by omega) ha]
      · rw [decodeSf_normal _ ha (by omega)]
    rw [hm]; exact mulsf_res_zero a b
  rw [ite_eq_right (fun h' => h6 ((mulsf_czero b).1 h'))]
  -- a subnormal operand
  rcases (show (f32Arg a).toNat % 2 ^ 31 < 2 ^ 23 ∨ 2 ^ 23 ≤ (f32Arg a).toNat % 2 ^ 31 by omega)
    with ha | ha <;>
  rcases (show (f32Arg b).toNat % 2 ^ 31 < 2 ^ 23 ∨ 2 ^ 23 ≤ (f32Arg b).toNat % 2 ^ 31 by omega)
    with hb | hb
  · exact mulsf_res_eq (mulsfSubn_sub_sub a b (by omega) ha (by omega) hb)
  · exact mulsf_res_eq (mulsfSubn_sub_normal a b (by omega) ha hb (by omega))
  · exact mulsf_res_eq (mulsfSubn_normal_sub a b ha (by omega) (by omega) hb)
  · exfalso; omega

/-- Layer 2: the transcription of `__mulsf3` is zero-extended, and its low half is
`Binary32.mul` of the operands' low halves, any quiet NaN for a NaN. -/
theorem mulsf3Impl_agrees (a b : BitVec 64) :
    (mulsf3Impl a b).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.mul (f32Arg a) (f32Arg b)) (f32Arg (mulsf3Impl a b)) := by
  have hA := (f32Arg a).isLt
  have hB := (f32Arg b).isLt
  unfold mulsf3Impl
  by_cases c1 : 0xfd#64 < ((a >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64
  · rw [ite_eq_left c1]; exact mulsfSpecial_agrees a b (Or.inl ((mulsf_c a).1 c1))
  rw [ite_eq_right c1]
  by_cases c2 : 0xfd#64 < ((b >>> 23) &&& 0xff#64) + 0xffffffffffffffff#64
  · rw [ite_eq_left c2]; exact mulsfSpecial_agrees a b (Or.inr ((mulsf_c b).1 c2))
  rw [ite_eq_right c2]
  have c1' := not_or.1 (fun h => c1 ((mulsf_c a).2 h))
  have c2' := not_or.1 (fun h => c2 ((mulsf_c b).2 h))
  have c1a := c1'.1
  have c1b := c1'.2
  have c2a := c2'.1
  have c2b := c2'.2
  exact mulsf_res_eq (mulsfHot_agrees a b (by omega) (by omega) (by omega) (by omega))

end Builtins.Float
