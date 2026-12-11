import Builtins.Float.Muldf3.Bits

/-!
# `__muldf3`, layer 2: the classification block (proved)

`muldf3Front a b` (the early returns and the subnormal normalization), by the
magnitudes `|a| = a mod 2^63`, `|b|`:

* `front_nan_a`, `front_nan_b`: a NaN operand returns it with the quiet bit set (`a`
  first);
* `front_inf_a`, `front_inf_b`: `∞·0` returns `qNaN`, `∞·x` returns `sign | ∞`;
* `front_zero_a`, `front_zero_b`: `0·x` (finite `x`) returns the sign;
* `front_nn`, `front_sn`, `front_ns`, `front_ss`: finite nonzero operands, normal (`n`)
  or subnormal (`s`), give the operands of the product: the fraction registers,
  `normSig` of a subnormal's, and `scale` the sum of the `12 - clz` corrections.

Each is `muldf3Front` unfolded, its tests read as magnitude comparisons (`expSpecial_iff`,
`toNat_abs`), then every branch closed by `omega` (contradictory tests) or `rfl`.
-/

namespace Builtins.Float.Muldf3

open Ieee754.Binary64

theorem abs_gt_inf (x : BitVec 64) :
    0x7ff0000000000000#64 < x &&& 0x7fffffffffffffff#64 ↔
      0x7ff0000000000000 < x.toNat % 2 ^ 63 := by
  rw [BitVec.lt_def, toNat_abs]; rfl

theorem abs_eq_inf (x : BitVec 64) :
    x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64 ↔
      x.toNat % 2 ^ 63 = 0x7ff0000000000000 := by
  rw [← BitVec.toNat_inj, toNat_abs]; rfl

theorem abs_eq_zero (x : BitVec 64) :
    x &&& 0x7fffffffffffffff#64 = 0#64 ↔ x.toNat % 2 ^ 63 = 0 := by
  rw [← BitVec.toNat_inj, toNat_abs]; rfl

theorem abs_lt_implicit (x : BitVec 64) :
    x &&& 0x7fffffffffffffff#64 < 0x10000000000000#64 ↔ x.toNat % 2 ^ 63 < 2 ^ 52 := by
  rw [BitVec.lt_def, toNat_abs]; rfl

/-- `muldf3Front` with its tests on magnitudes. -/
theorem front_eq (a b : BitVec 64) :
    muldf3Front a b =
      if ¬ ((a.toNat % 2 ^ 63 < 2 ^ 52 ∨ 0x7ff0000000000000 ≤ a.toNat % 2 ^ 63) ∨
          (b.toNat % 2 ^ 63 < 2 ^ 52 ∨ 0x7ff0000000000000 ≤ b.toNat % 2 ^ 63)) then
        .inr ⟨a &&& 0xfffffffffffff#64, b &&& 0xfffffffffffff#64, 0#64⟩
      else if 0x7ff0000000000000 < a.toNat % 2 ^ 63 then .inl (a ||| 0x8000000000000#64)
      else if 0x7ff0000000000000 < b.toNat % 2 ^ 63 then .inl (b ||| 0x8000000000000#64)
      else if a.toNat % 2 ^ 63 = 0x7ff0000000000000 then
        (if b.toNat % 2 ^ 63 = 0 then .inl 0x7ff8000000000000#64
         else .inl (signOf a b ||| 0x7ff0000000000000#64))
      else if b.toNat % 2 ^ 63 = 0x7ff0000000000000 then
        (if a.toNat % 2 ^ 63 = 0 then .inl 0x7ff8000000000000#64
         else .inl (signOf a b ||| 0x7ff0000000000000#64))
      else if a.toNat % 2 ^ 63 = 0 then .inl (signOf a b)
      else if b.toNat % 2 ^ 63 = 0 then .inl (signOf a b)
      else .inr (if a.toNat % 2 ^ 63 < 2 ^ 52 then
          normB (b &&& 0x7fffffffffffffff#64) (b &&& 0xfffffffffffff#64)
            (normSig (a &&& 0xfffffffffffff#64)) (12#64 - clz64 (a &&& 0xfffffffffffff#64))
        else normB (b &&& 0x7fffffffffffffff#64) (b &&& 0xfffffffffffff#64)
            (a &&& 0xfffffffffffff#64) 0#64) := by
  unfold muldf3Front
  simp only [expSpecial_iff, abs_gt_inf, abs_eq_inf, abs_eq_zero, abs_lt_implicit]

theorem normB_eq (b : BitVec 64) (bSig aSig scale : BitVec 64) :
    normB (b &&& 0x7fffffffffffffff#64) bSig aSig scale =
      if b.toNat % 2 ^ 63 < 2 ^ 52 then ⟨aSig, normSig bSig, scale - clz64 bSig + 12#64⟩
      else ⟨aSig, bSig, scale⟩ := by
  unfold normB; simp only [abs_lt_implicit]

theorem front_nan_a {a b : BitVec 64} (ha : 0x7ff0000000000000 < a.toNat % 2 ^ 63) :
    muldf3Front a b = .inl (a ||| 0x8000000000000#64) := by
  rw [front_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

theorem front_nan_b {a b : BitVec 64} (ha : a.toNat % 2 ^ 63 ≤ 0x7ff0000000000000)
    (hb : 0x7ff0000000000000 < b.toNat % 2 ^ 63) :
    muldf3Front a b = .inl (b ||| 0x8000000000000#64) := by
  rw [front_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

theorem front_inf_a {a b : BitVec 64} (ha : a.toNat % 2 ^ 63 = 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) :
    muldf3Front a b = .inl (if b.toNat % 2 ^ 63 = 0 then 0x7ff8000000000000#64
      else signOf a b ||| 0x7ff0000000000000#64) := by
  rw [front_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

theorem front_inf_b {a b : BitVec 64} (ha : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 = 0x7ff0000000000000) :
    muldf3Front a b = .inl (if a.toNat % 2 ^ 63 = 0 then 0x7ff8000000000000#64
      else signOf a b ||| 0x7ff0000000000000#64) := by
  rw [front_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

theorem front_zero_a {a b : BitVec 64} (ha : a.toNat % 2 ^ 63 = 0)
    (hb : b.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    muldf3Front a b = .inl (signOf a b) := by
  rw [front_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

theorem front_zero_b {a b : BitVec 64} (ha : 0 < a.toNat % 2 ^ 63)
    (ha' : a.toNat % 2 ^ 63 < 0x7ff0000000000000) (hb : b.toNat % 2 ^ 63 = 0) :
    muldf3Front a b = .inl (signOf a b) := by
  rw [front_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

/-- Both operands normal. -/
theorem front_nn {a b : BitVec 64} (ha : 2 ^ 52 ≤ a.toNat % 2 ^ 63)
    (ha' : a.toNat % 2 ^ 63 < 0x7ff0000000000000) (hb : 2 ^ 52 ≤ b.toNat % 2 ^ 63)
    (hb' : b.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    muldf3Front a b = .inr ⟨a &&& 0xfffffffffffff#64, b &&& 0xfffffffffffff#64, 0#64⟩ := by
  rw [front_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

/-- `a` subnormal, `b` normal. -/
theorem front_sn {a b : BitVec 64} (ha : 0 < a.toNat % 2 ^ 63) (ha' : a.toNat % 2 ^ 63 < 2 ^ 52)
    (hb : 2 ^ 52 ≤ b.toNat % 2 ^ 63) (hb' : b.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    muldf3Front a b = .inr ⟨normSig (a &&& 0xfffffffffffff#64), b &&& 0xfffffffffffff#64,
      12#64 - clz64 (a &&& 0xfffffffffffff#64)⟩ := by
  rw [front_eq, normB_eq, normB_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

/-- `a` normal, `b` subnormal. -/
theorem front_ns {a b : BitVec 64} (ha : 2 ^ 52 ≤ a.toNat % 2 ^ 63)
    (ha' : a.toNat % 2 ^ 63 < 0x7ff0000000000000) (hb : 0 < b.toNat % 2 ^ 63)
    (hb' : b.toNat % 2 ^ 63 < 2 ^ 52) :
    muldf3Front a b = .inr ⟨a &&& 0xfffffffffffff#64, normSig (b &&& 0xfffffffffffff#64),
      0#64 - clz64 (b &&& 0xfffffffffffff#64) + 12#64⟩ := by
  rw [front_eq, normB_eq, normB_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

/-- Both operands subnormal. -/
theorem front_ss {a b : BitVec 64} (ha : 0 < a.toNat % 2 ^ 63) (ha' : a.toNat % 2 ^ 63 < 2 ^ 52)
    (hb : 0 < b.toNat % 2 ^ 63) (hb' : b.toNat % 2 ^ 63 < 2 ^ 52) :
    muldf3Front a b = .inr ⟨normSig (a &&& 0xfffffffffffff#64),
      normSig (b &&& 0xfffffffffffff#64),
      12#64 - clz64 (a &&& 0xfffffffffffff#64) - clz64 (b &&& 0xfffffffffffff#64) + 12#64⟩ := by
  rw [front_eq, normB_eq, normB_eq]
  generalize a.toNat % 2 ^ 63 = A at *
  generalize b.toNat % 2 ^ 63 = B at *
  repeat' split
  all_goals first | rfl | omega

end Builtins.Float.Muldf3
