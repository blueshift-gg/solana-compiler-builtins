import Builtins.Float.Muldf3.Annot

/-! # `__muldf3`, layer 1: the two `leading_zeros`

The obligations of the cut points before and after each inline `leading_zeros` (`e + 167`,
`e + 214` for `a`; `e + 224`, `e + 269` for `b`; `Builtins/Float/Muldf3/Annot.lean`). The
SWAR code is matched against `clz64` here. -/

namespace Builtins.Float.Muldf3

open Sbpf

-- Each obligation elaborates in a few seconds (Lean 4.36); the heartbeat caps leave ample
-- headroom, so that a toolchain or tactic regression fails fast instead of hanging.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 167` (`a`'s `leading_zeros`). -/
theorem vc_167 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 167) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mul_inv hinv I167
  have h8 := hinv.2
  replace hinv := hinv.1
  mul_exec [ann, hinv, h8, I214, normSig, normShift, clz64, smear64, popcount64]
  all_goals clear hinv h8
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 214`. -/
theorem vc_214 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 214) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mul_inv hinv I214
  have h8 := hinv.2
  replace hinv := hinv.1
  mul_exec [ann, hinv, h8, I26, I224, normB, normShift]
  all_goals clear hinv h8
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 224` (`b`'s `leading_zeros`). -/
theorem vc_224 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 224) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mul_inv hinv I224
  mul_exec [ann, hinv, I269, normSig, normShift, clz64, smear64, popcount64]
  all_goals clear hinv
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 269`. -/
theorem vc_269 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 269) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mul_inv hinv I269
  mul_exec [ann, hinv, I26, normShift]
  all_goals clear hinv
  mul_finish

end Builtins.Float.Muldf3
