import Builtins.Float.Powidf2.Bits
import Builtins.Float.Powidf2.Cost

/-!
# `__powidf2`: the transcription and the cost one stage at a time

The unfolding lemmas of `powidf2Impl` (`Builtins/Float/Powidf2/Impl.lean`) and of
`powidf2CostOf` (`Builtins/Float/Powidf2/Cost.lean`) on the bytecode's path conditions, for
the obligations of `Builtins/Float/Powidf2/Exact.lean`.
-/

namespace Builtins.Float.Powidf2

open Ieee754.Binary64 (oneBits)

/-- `powidf2Impl` on the exponent register `x`. -/
theorem powidf2Impl_reg (a x : BitVec 64) :
    powidf2Impl a (x.setWidth 32) =
      if (x.setWidth 32).toInt < 0 then Divdf3.divdf3Impl oneBits (powidf2Start a (powidf2Abs x))
      else if powidf2Abs x = 0#64 then oneBits else powidf2Start a (powidf2Abs x) := rfl

theorem powidf2Start_even {a n : BitVec 64} (h : n &&& 1#64 = 0#64) :
    powidf2Start a n = powidf2Trail a n 1 := by
  unfold powidf2Start; rw [ite_eq_left h]

theorem powidf2Start_odd {a n : BitVec 64} (h : ¬ n &&& 1#64 = 0#64) :
    powidf2Start a n = powidf2Rest a n 1 := by
  unfold powidf2Start; rw [ite_eq_right h]

theorem powidf2Rest_lt {a n : BitVec 64} {k : Nat} (h : n < powidf2Mask k) :
    powidf2Rest a n k = a := by
  unfold powidf2Rest; rw [ite_eq_left h]

theorem powidf2Rest_ge {a n : BitVec 64} {k : Nat} (h : ¬ n < powidf2Mask k) :
    powidf2Rest a n k = powidf2Loop a a n k := by
  unfold powidf2Rest; rw [ite_eq_right h]

theorem powidf2RestCostOf_lt {neg : Bool} {a n : BitVec 64} {k : Nat} (h : n < powidf2Mask k) :
    powidf2RestCostOf neg a n k = if neg then 7 + Divdf3.divdf3CostOf oneBits a else 3 := by
  unfold powidf2RestCostOf; rw [ite_eq_left h]

theorem powidf2RestCostOf_ge {neg : Bool} {a n : BitVec 64} {k : Nat} (h : ¬ n < powidf2Mask k) :
    powidf2RestCostOf neg a n k = 2 + powidf2LoopCostOf neg a a n k := by
  unfold powidf2RestCostOf; rw [ite_eq_right h]

theorem powidf2CostOf_pos_zero (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h : powidf2Abs x = 0#64) : powidf2CostOf a (x.setWidth 32) = 12 := by
  unfold powidf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_left h]

theorem powidf2CostOf_pos_even (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h0 : ¬ powidf2Abs x = 0#64) (h : powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 16 + powidf2TrailCostOf false a (powidf2Abs x) 1 := by
  unfold powidf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_right h0,
    ite_eq_left h]
  omega

theorem powidf2CostOf_pos_odd (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h0 : ¬ powidf2Abs x = 0#64) (h : ¬ powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 15 + powidf2RestCostOf false a (powidf2Abs x) 1 := by
  unfold powidf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_right h0,
    ite_eq_right h]

theorem powidf2CostOf_neg_even (a x : BitVec 64) (hs : (x.setWidth 32).toInt < 0)
    (h : powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 14 + powidf2TrailCostOf true a (powidf2Abs x) 1 := by
  unfold powidf2CostOf
  simp only [hs, ite_true]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_left h]

theorem powidf2CostOf_neg_odd (a x : BitVec 64) (hs : (x.setWidth 32).toInt < 0)
    (h : ¬ powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 14 + powidf2RestCostOf true a (powidf2Abs x) 1 := by
  unfold powidf2CostOf
  simp only [hs, ite_true]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_right h]

/-- `n < 2^32` for `n = |b|`. -/
theorem powidf2Abs_lt32 (x : BitVec 64) : (powidf2Abs x).toNat < 2 ^ 32 := by
  have := powidf2Abs_lt x; omega

end Builtins.Float.Powidf2
