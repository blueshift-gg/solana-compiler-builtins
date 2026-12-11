import Builtins.Float.Powidf2.Bits
import Builtins.Float.Powidf2.Cost

/-!
# `__powidf2`: the exact cost one round at a time

The unfolding lemmas of `powidf2CostOf`'s loops (`Builtins/Float/Powidf2/Cost.lean`) on the
bytecode's path conditions, for the obligations of `Builtins/Float/Powidf2/Exact.lean`.
-/

namespace Builtins.Float.Powidf2

open Ieee754.Binary64 (oneBits)

/-! ## Unfolding the cost one round, on the bytecode's path conditions -/

theorem powidf2LoopCostOf_done {a r n : BitVec 64} (h : n < 2#64) : powidf2LoopCostOf a r n = 0 := by
  rw [powidf2LoopCostOf]; simp [show n ≤ 1#64 by bv_omega]

theorem powidf2LoopCostOf_step {a r n : BitVec 64} (h : 2#64 ≤ n) :
    powidf2LoopCostOf a r n =
      11 + Muldf3.muldf3CostOf a a +
        (if n &&& 2#64 = 0#64 then 0 else 5 + Muldf3.muldf3CostOf r (mulI a a)) +
        powidf2LoopCostOf (mulI a a) (if n &&& 2#64 = 0#64 then r else mulI r (mulI a a)) (n >>> 1) := by
  rw [powidf2LoopCostOf]; simp only [show ¬ n ≤ 1#64 by bv_omega, ite_false]

theorem powidf2TrailCostOf_even {neg : Bool} {a n : BitVec 64} (hne : n ≠ 0#64)
    (hev : n &&& 1#64 = 0#64) :
    powidf2TrailCostOf neg a n = 9 + Muldf3.muldf3CostOf a a + powidf2TrailCostOf neg (mulI a a) (n >>> 1) := by
  rw [powidf2TrailCostOf]; simp only [hne, hev, ite_false, ite_true]

theorem powidf2TrailCostOf_odd {neg : Bool} {a n : BitVec 64} (hne : n ≠ 0#64)
    (hod : ¬ n &&& 1#64 = 0#64) : powidf2TrailCostOf neg a n = powidf2RestCostOf neg a n := by
  rw [powidf2TrailCostOf]; simp only [hne, hod, ite_false]

theorem powidf2RestCostOf_lt {neg : Bool} {a n : BitVec 64} (h : n < 2#64) :
    powidf2RestCostOf neg a n = if neg then 9 + Divdf3.divdf3CostOf oneBits a else 4 := by
  simp only [powidf2RestCostOf, h, ite_true, Nat.add_zero, powidf2Loop_done (show n ≤ 1#64 by bv_omega)]

theorem powidf2RestCostOf_ge {neg : Bool} {a n : BitVec 64} (h : 2#64 ≤ n) :
    powidf2RestCostOf neg a n =
      (if neg then 9 + Divdf3.divdf3CostOf oneBits (powidf2Loop a a n) else 4) +
        ((if neg then 2 else 3) + powidf2LoopCostOf a a n) := by
  simp only [powidf2RestCostOf, show ¬ n < 2#64 by bv_omega, ite_false]

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

theorem powidf2TrailCostOf_shr_odd {neg : Bool} {a n : BitVec 64} (h2 : ¬ n &&& 2#64 = 0#64) :
    powidf2TrailCostOf neg a (n >>> 1) = powidf2RestCostOf neg a (n >>> 1) :=
  powidf2TrailCostOf_odd (powidf2_shr_ne_zero h2) (fun h => h2 ((powidf2_shr_and_one n).mp h))

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

/-! ## The cost of the entry's paths -/

theorem powidf2_ne_zero_of_odd {n : BitVec 64} (h : ¬ n &&& 1#64 = 0#64) : n ≠ 0#64 := by
  rintro rfl; exact h rfl

theorem powidf2CostOf_neg_even (a x : BitVec 64) (hs : (x.setWidth 32).toInt < 0)
    (h : powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 14 + powidf2TrailCostOf true a (powidf2Abs x) := by
  unfold powidf2CostOf
  simp only [hs, ite_true]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_left h]

theorem powidf2CostOf_neg_odd (a x : BitVec 64) (hs : (x.setWidth 32).toInt < 0)
    (h : ¬ powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 13 + powidf2RestCostOf true a (powidf2Abs x) := by
  unfold powidf2CostOf
  simp only [hs, ite_true]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_right h,
    powidf2TrailCostOf_odd (powidf2_ne_zero_of_odd h) h]

theorem powidf2CostOf_pos_zero (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h : powidf2Abs x = 0#64) : powidf2CostOf a (x.setWidth 32) = 12 := by
  unfold powidf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_left h]

theorem powidf2CostOf_pos_even (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h0 : ¬ powidf2Abs x = 0#64) (h : powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 18 + powidf2TrailCostOf false a (powidf2Abs x) := by
  unfold powidf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl, ite_eq_right h0, ite_eq_left h]

theorem powidf2CostOf_pos_odd (a x : BitVec 64) (hs : ¬ (x.setWidth 32).toInt < 0)
    (h : ¬ powidf2Abs x &&& 1#64 = 0#64) :
    powidf2CostOf a (x.setWidth 32) = 16 + powidf2RestCostOf false a (powidf2Abs x) := by
  unfold powidf2CostOf
  simp only [hs, ite_false]
  rw [show BitVec.ofNat 64 (x.setWidth 32).toInt.natAbs = powidf2Abs x from rfl,
    ite_eq_right (powidf2_ne_zero_of_odd h), ite_eq_right h, powidf2TrailCostOf_odd (powidf2_ne_zero_of_odd h) h]

end Builtins.Float.Powidf2

namespace Builtins.Float.Powidf2

theorem powidf2LoopCostOf_done_shr {a r n : BitVec 64} (h : n ≤ 3#64) :
    powidf2LoopCostOf a r (n >>> 1) = 0 :=
  powidf2LoopCostOf_done (by bv_omega)

end Builtins.Float.Powidf2
