import Builtins.Float.Muldf3.Annot

/-! # `__muldf3`, layer 1: the product and the rounding

The obligations of the join `e + 26` (the limb product and the one-bit normalization, to
the join `e + 95` or the overflow `exit`) and of `e + 95` (overflow, the subnormal shift
and rounding, to the `exit`); see `Builtins/Float/Muldf3/Annot.lean`. -/

namespace Builtins.Float.Muldf3

open Sbpf

-- Each obligation elaborates in a few seconds (Lean 4.36); the heartbeat caps leave ample
-- headroom, so that a toolchain or tactic regression fails fast instead of hanging.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 26`. -/
theorem vc_26 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 26) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mul_inv hinv I26
  mul_exec [ann, hinv, I95, muldf3Core, wideMul, muldf3Round]
  all_goals clear hinv
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 95`. -/
theorem vc_95 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 95) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mul_inv hinv I95
  mul_exec [ann, hinv, muldf3RoundFinite, muldf3Pack]
  all_goals clear hinv
  mul_finish

end Builtins.Float.Muldf3
