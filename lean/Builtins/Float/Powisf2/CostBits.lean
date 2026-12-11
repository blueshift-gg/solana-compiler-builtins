import Builtins.Float.Powisf2.Bits
import Builtins.Float.Powisf2.Cost

/-!
# `__powisf2`: the transcription and the cost one stage at a time

The unfolding lemmas of `powisf2Impl` (`Builtins/Float/Powisf2/Impl.lean`) and of
`powisf2CostOf` (`Builtins/Float/Powisf2/Cost.lean`) on the bytecode's path conditions, for
the obligations of `Builtins/Float/Powisf2/Exact.lean`.
-/

namespace Builtins.Float.Powisf2

/-- `powisf2Impl` on the exponent register `x`. -/
theorem powisf2Impl_reg (a x : BitVec 64) :
    powisf2Impl a (x.setWidth 32) =
      if (x.setWidth 32).toInt < 0 then divI oneReg (powisfStart false a (powisf2Abs x))
      else if powisf2Abs x = 0#64 then oneReg else powisfStart true a (powisf2Abs x) := rfl

theorem powisfStart_even {q : Bool} {a n : BitVec 64} (h : n &&& 1#64 = 0#64) :
    powisfStart q a n = powisfTrail q a n 1 := by
  unfold powisfStart; rw [ite_eq_left h]

theorem powisfStart_odd {q : Bool} {a n : BitVec 64} (h : ¬ n &&& 1#64 = 0#64) :
    powisfStart q a n = powisfRest q a n 1 := by
  unfold powisfStart; rw [ite_eq_right h]

theorem powisfRest_lt {q : Bool} {a n : BitVec 64} {k : Nat} (h : n < powisfMask k) :
    powisfRest q a n k = if q then powisfQuiet a else a := by
  unfold powisfRest; rw [ite_eq_left h]

theorem powisfRest_ge {q : Bool} {a n : BitVec 64} {k : Nat} (h : ¬ n < powisfMask k) :
    powisfRest q a n k = powisfLoop a a n k := by
  unfold powisfRest; rw [ite_eq_right h]

theorem powisfRestCostOf_lt {neg : Bool} {a n : BitVec 64} {k : Nat} (h : n < powisfMask k) :
    powisfRestCostOf neg a n k = if neg then 8 + Divsf3.divsf3CostOf oneReg a else 10 := by
  unfold powisfRestCostOf; rw [ite_eq_left h]

theorem powisfRestCostOf_ge {neg : Bool} {a n : BitVec 64} {k : Nat} (h : ¬ n < powisfMask k) :
    powisfRestCostOf neg a n k = (if neg then 6 else 2) + powisfLoopCostOf neg a a n k := by
  unfold powisfRestCostOf; rw [ite_eq_right h]

theorem powisf2CostOf_pos_zero (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h : powisf2Abs x = 0#64) : powisf2CostOf a (x.setWidth 32) = 12 := by
  unfold powisf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powisf2Abs x from rfl, ite_eq_left h]

theorem powisf2CostOf_pos_even (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h0 : ¬ powisf2Abs x = 0#64) (h : powisf2Abs x &&& 1#64 = 0#64) :
    powisf2CostOf a (x.setWidth 32) = 14 + powisfTrailCostOf false a (powisf2Abs x) 1 := by
  unfold powisf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powisf2Abs x from rfl, ite_eq_right h0,
    ite_eq_left h]

theorem powisf2CostOf_pos_odd (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h0 : ¬ powisf2Abs x = 0#64) (h : ¬ powisf2Abs x &&& 1#64 = 0#64) :
    powisf2CostOf a (x.setWidth 32) = 14 + powisfRestCostOf false a (powisf2Abs x) 1 := by
  unfold powisf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powisf2Abs x from rfl, ite_eq_right h0,
    ite_eq_right h]

theorem powisf2CostOf_neg_even (a x : BitVec 64) (hs : (x.setWidth 32).toInt < 0)
    (h : powisf2Abs x &&& 1#64 = 0#64) :
    powisf2CostOf a (x.setWidth 32) = 14 + powisfTrailCostOf true a (powisf2Abs x) 1 := by
  unfold powisf2CostOf
  simp only [hs, ite_true]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powisf2Abs x from rfl, ite_eq_left h]

theorem powisf2CostOf_neg_odd (a x : BitVec 64) (hs : (x.setWidth 32).toInt < 0)
    (h : ¬ powisf2Abs x &&& 1#64 = 0#64) :
    powisf2CostOf a (x.setWidth 32) = 14 + powisfRestCostOf true a (powisf2Abs x) 1 := by
  unfold powisf2CostOf
  simp only [hs, ite_true]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powisf2Abs x from rfl, ite_eq_right h]

/-- `n < 2^32` for `n = |b|`. -/
theorem powisf2Abs_lt32 (x : BitVec 64) : (powisf2Abs x).toNat < 2 ^ 32 := by
  have := powisf2Abs_lt x; omega

end Builtins.Float.Powisf2
