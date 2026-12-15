import Builtins.Float.Muldf3.Front
import Builtins.Float.Muldf3.Core

/-!
# `__muldf3`, layer 2: the transcription is IEEE multiplication (proved)

`muldf3Impl_agrees`: for all bit patterns `a`, `b`,
`AgreesNaN (Binary64.mul a b) (muldf3Impl a b)`: the transcription of
`src/float/muldf3.rs` (`Builtins/Float/Muldf3/Impl.lean`) returns the model's correctly
rounded product, bit for bit (the sign of zero included), and a NaN where the model's is
NaN.

* **Special operands** (`decode_cases` on both, `Front.lean` for the early returns):
  NaN operands give `x | QUIET_BIT` (a NaN, `isNaN_or_quiet`); `∞·0` gives `qNaN`;
  `∞·x` gives `sign | ∞ = infBits (sa ^^ sb)` (`signOf_eq`, `signBit_or_inf`); `0·x`
  gives `sign = zeroBits (sa ^^ sb)`.
* **Finite nonzero operands** (`impl_finite`): `norm_normal`/`norm_sub` (`Bits.lean`)
  give each operand as `M = m·2^u ∈ [2^52, 2^53)` with an exponent contribution
  `e + 1075 - u`; `front_nn`/`sn`/`ns`/`ss` (`Front.lean`) the registers the product
  sees, whose exponent sum `aExp + bExp + scale` holds the sum of the contributions
  (`toInt_add_eq`, `toInt_sub_eq`); and `muldf3Core_eq` (`Core.lean`: the 128-bit
  product `Wide.lean`, the rounding `Pack.lean`) gives `roundExact (ma·mb) (ea + eb)`,
  the model's `mul`.
-/

namespace Builtins.Float.Muldf3

open Ieee754.Binary64

/-- A register sum of two small signed values. -/
theorem toInt_add_eq {x y : BitVec 64} {i j k : Int} (hx : x.toInt = i) (hy : y.toInt = j)
    (hi1 : -2 ^ 61 ≤ i) (hi2 : i ≤ 2 ^ 61) (hj1 : -2 ^ 61 ≤ j) (hj2 : j ≤ 2 ^ 61)
    (hk : i + j = k) : (x + y).toInt = k := by
  rw [BitVec.toInt_add, hx, hy, Int.bmod_eq_of_le (by omega) (by omega)]; exact hk

/-- A register difference of two small signed values. -/
theorem toInt_sub_eq {x y : BitVec 64} {i j k : Int} (hx : x.toInt = i) (hy : y.toInt = j)
    (hi1 : -2 ^ 61 ≤ i) (hi2 : i ≤ 2 ^ 61) (hj1 : -2 ^ 61 ≤ j) (hj2 : j ≤ 2 ^ 61)
    (hk : i - j = k) : (x - y).toInt = k := by
  rw [BitVec.toInt_sub, hx, hy, Int.bmod_eq_of_le (by omega) (by omega)]; exact hk

theorem toInt_12 : (12#64).toInt = 12 := rfl
theorem toInt_0 : (0#64).toInt = 0 := rfl

/-- **Finite nonzero operands.** -/
theorem impl_finite {a b : BitVec 64} {ma mb : Nat} {ea eb : Int}
    (hda : decode a = .finite (Ieee754.Binary64.sign a) ma ea)
    (hdb : decode b = .finite (Ieee754.Binary64.sign b) mb eb)
    (ha0 : 0 < a.toNat % 2 ^ 63) (ha1 : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hb0 : 0 < b.toNat % 2 ^ 63) (hb1 : b.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    muldf3Impl a b =
      roundExact (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) (ma * mb) (ea + eb) := by
  unfold muldf3Impl
  rw [signOf_eq]
  by_cases hsa : a.toNat % 2 ^ 63 < 2 ^ 52 <;> by_cases hsb : b.toNat % 2 ^ 63 < 2 ^ 52
  · -- both subnormal
    rw [front_ss ha0 hsa hb0 hsb, Sum.elim_inr]
    obtain ⟨ua, -, hA1, hA2, hM1, hM2, hXa, hXa1, hXa2, hEa, -, -⟩ := norm_sub hda hsa
    obtain ⟨ub, -, hB1, hB2, hN1, hN2, hXb, hXb1, hXb2, hEb, hcb1, hcb2⟩ := norm_sub hdb hsb
    rw [hEa, hEb]
    -- opaque registers (`omega` stalls on `toInt` of register arithmetic)
    generalize 12#64 - clz64 (a &&& 0xfffffffffffff#64) = ra at hXa ⊢
    generalize hcbv : clz64 (b &&& 0xfffffffffffff#64) = cb at hcb1 hcb2 hXb ⊢
    have hcb : cb.toInt = 12 - (eb + 1075 - ub) := by
      have := toInt_sub_eq (x := 12#64) (y := cb) toInt_12 rfl (by decide) (by decide)
        (by omega) (by omega) rfl
      rw [hXb] at this; omega
    exact muldf3Core_eq _ _ _ _ hA1 hA2 hM1 hM2 hB1 hB2 hN1 hN2
      (toInt_add_eq (toInt_add_eq toInt_0 toInt_0 (by decide) (by decide) (by decide)
        (by decide) rfl)
        (toInt_add_eq (toInt_sub_eq hXa hcb (by omega) (by omega) (by omega) (by omega) rfl)
          toInt_12 (by omega) (by omega) (by decide) (by decide) rfl)
        (by decide) (by decide) (by omega) (by omega) (by omega))
      hXa1 (by omega) hXb1 (by omega)
  · -- `a` subnormal, `b` normal
    rw [front_sn ha0 hsa (by omega) hb1, Sum.elim_inr]
    obtain ⟨ua, -, hA1, hA2, hM1, hM2, hXa, hXa1, hXa2, hEa, -, -⟩ := norm_sub hda hsa
    obtain ⟨hB1, hB2, hN1, hN2, hXb, hXb1, hXb2⟩ := norm_normal hdb (by omega)
    rw [hEa]
    generalize 12#64 - clz64 (a &&& 0xfffffffffffff#64) = ra at hXa ⊢
    generalize expOf b = rb at hXb ⊢
    exact muldf3Core_eq _ _ _ _ hA1 hA2 hM1 hM2 hB1 hB2 hN1 hN2
      (toInt_add_eq (toInt_add_eq hXb toInt_0 (by omega) (by omega) (by decide)
        (by decide) rfl) hXa (by omega) (by omega) (by omega) (by omega) (by omega))
      hXa1 (by omega) (by omega) (by omega)
  · -- `a` normal, `b` subnormal
    rw [front_ns (by omega) ha1 hb0 hsb, Sum.elim_inr]
    obtain ⟨hA1, hA2, hM1, hM2, hXa, hXa1, hXa2⟩ := norm_normal hda (by omega)
    obtain ⟨ub, -, hB1, hB2, hN1, hN2, hXb, hXb1, hXb2, hEb, hcb1, hcb2⟩ := norm_sub hdb hsb
    rw [hEb]
    generalize expOf a = ra at hXa ⊢
    generalize clz64 (b &&& 0xfffffffffffff#64) = cb at hcb1 hcb2 hXb ⊢
    have hcb : cb.toInt = 12 - (eb + 1075 - ub) := by
      have := toInt_sub_eq (x := 12#64) (y := cb) toInt_12 rfl (by decide) (by decide)
        (by omega) (by omega) rfl
      rw [hXb] at this; omega
    exact muldf3Core_eq _ _ _ _ hA1 hA2 hM1 hM2 hB1 hB2 hN1 hN2
      (toInt_add_eq (toInt_add_eq toInt_0 hXa (by decide) (by decide) (by omega)
        (by omega) rfl)
        (toInt_add_eq (toInt_sub_eq toInt_0 hcb (by decide) (by decide) (by omega) (by omega) rfl)
          toInt_12 (by omega) (by omega) (by decide) (by decide) rfl)
        (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) hXb1 (by omega)
  · -- both normal
    rw [front_nn (by omega) ha1 (by omega) hb1, Sum.elim_inr]
    obtain ⟨hA1, hA2, hM1, hM2, hXa, hXa1, hXa2⟩ := norm_normal hda (by omega)
    obtain ⟨hB1, hB2, hN1, hN2, hXb, hXb1, hXb2⟩ := norm_normal hdb (by omega)
    exact muldf3Core_eq _ _ _ _ hA1 hA2 hM1 hM2 hB1 hB2 hN1 hN2
      (toInt_add_eq (toInt_add_eq hXb hXa (by omega) (by omega) (by omega) (by omega) rfl)
        toInt_0 (by omega) (by omega) (by decide) (by decide) (by omega))
      (by omega) (by omega) (by omega) (by omega)

theorem isNaN_nanBits : isNaN nanBits = true := by decide
theorem isNaN_qnan : isNaN 0x7ff8000000000000#64 = true := by decide

theorem signOf_or_inf (a b : BitVec 64) :
    signOf a b ||| 0x7ff0000000000000#64 =
      infBits (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) := by
  rw [signOf_eq, signBit_or_inf]

theorem agreesNaN_of_isNaN {e r : BitVec 64} (he : isNaN e = true) (hr : isNaN r = true) :
    AgreesNaN e r := by
  unfold AgreesNaN; rw [ite_eq_left he]; exact hr

/-- **`__muldf3`'s transcription is IEEE multiplication.** -/
theorem muldf3Impl_agrees (a b : BitVec 64) : AgreesNaN (mul a b) (muldf3Impl a b) := by
  rcases decode_cases a with ⟨hda, ha⟩ | ⟨hda, ha⟩ | ⟨hda, ha⟩ | ⟨ma, ea, hda, ha0, ha1⟩
  · -- `a` NaN
    have : mul a b = nanBits := by unfold mul; rw [hda]
    rw [this, muldf3Impl, front_nan_a ha]
    exact agreesNaN_of_isNaN isNaN_nanBits (isNaN_or_quiet ha)
  all_goals rcases decode_cases b with ⟨hdb, hb⟩ | ⟨hdb, hb⟩ | ⟨hdb, hb⟩ | ⟨mb, eb, hdb, hb0, hb1⟩
  -- `b` NaN
  all_goals try (
    have : mul a b = nanBits := by unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_nan_b (by omega) hb]
    exact agreesNaN_of_isNaN isNaN_nanBits (isNaN_or_quiet hb))
  · -- ∞ · ∞
    have : mul a b = infBits (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) := by
      unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_inf_a ha (by omega), ite_eq_right (by omega)]
    simp only [Sum.elim_inl, id, signOf_or_inf]; exact agreesNaN_refl _
  · -- ∞ · 0
    have : mul a b = nanBits := by unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_inf_a ha (by omega), ite_eq_left hb]
    exact agreesNaN_of_isNaN isNaN_nanBits isNaN_qnan
  · -- ∞ · finite
    have : mul a b = infBits (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) := by
      unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_inf_a ha (by omega), ite_eq_right (by omega)]
    simp only [Sum.elim_inl, id, signOf_or_inf]; exact agreesNaN_refl _
  · -- 0 · ∞
    have : mul a b = nanBits := by unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_inf_b (by omega) hb, ite_eq_left ha]
    exact agreesNaN_of_isNaN isNaN_nanBits isNaN_qnan
  · -- 0 · 0
    have : mul a b = zeroBits (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) := by
      unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_zero_a ha (by omega)]
    simp only [Sum.elim_inl, id, signOf_eq]; exact agreesNaN_refl _
  · -- 0 · finite
    have : mul a b = zeroBits (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) := by
      unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_zero_a ha (by omega)]
    simp only [Sum.elim_inl, id, signOf_eq]; exact agreesNaN_refl _
  · -- finite · ∞
    have : mul a b = infBits (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) := by
      unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_inf_b ha1 hb, ite_eq_right (by omega)]
    simp only [Sum.elim_inl, id, signOf_or_inf]; exact agreesNaN_refl _
  · -- finite · 0
    have : mul a b = zeroBits (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b) := by
      unfold mul; rw [hda, hdb]
    rw [this, muldf3Impl, front_zero_b ha0 ha1 hb]
    simp only [Sum.elim_inl, id, signOf_eq]; exact agreesNaN_refl _
  · -- finite · finite
    have : mul a b = roundExact (Ieee754.Binary64.sign a ^^ Ieee754.Binary64.sign b)
        (ma * mb) (ea + eb) := by
      unfold mul; rw [hda, hdb]
    rw [this, impl_finite hda hdb ha0 ha1 hb0 hb1]
    exact agreesNaN_refl _

end Builtins.Float.Muldf3
