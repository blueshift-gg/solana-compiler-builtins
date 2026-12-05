import Builtins.Float.Muldf3.Annot

/-! # `__muldf3`, layer 1: the entry and the special-case block

The entry obligation (to the join `e + 26` or the special-case block `e + 77`) and the
obligation of `e + 77` (to the special-case `exit`s, the join, or a `leading_zeros` at
`e + 167`/`e + 224`); see `Builtins/Float/Muldf3/Annot.lean`. -/

namespace Builtins.Float.Muldf3

open Sbpf

-- Each obligation elaborates in a few seconds (Lean 4.36); the heartbeat caps leave ample
-- headroom, so that a toolchain or tactic regression fails fast instead of hanging.

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The entry obligation. -/
theorem vc_entry : EntryVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) := by
  simp only [Sbpf.EntryVC, Sbpf.reduceClosedGetD]
  intro s0 _ _
  mul_exec [ann, I26, I77, muldf3Impl, muldf3Front, expOf, signOf, expSpecial, sum_elim_ite]
  mul_finish

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
/-- The obligation of the cut point `e + 77`. -/
theorem vc_77 : CutVC Builtins.Generated.program e₀ muldf3ImplSpec (ann e₀) (e₀ + 77) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mul_inv hinv I77
  have h0 := hinv.1
  have h2 := hinv.2.1
  have h1 := hinv.2.2.1
  have h6 := hinv.2.2.2.1
  have h3 := hinv.2.2.2.2.1
  have h5 := hinv.2.2.2.2.2.1
  have h4 := hinv.2.2.2.2.2.2.1
  have hs := hinv.2.2.2.2.2.2.2
  clear hinv
  mul_exec [ann, h0, h2, h1, h6, h3, h5, h4, hs, I26, I167, I224, muldf3Impl, muldf3Front, normB,
    sum_elim_ite]
  all_goals clear h0 h2 h1 h6 h3 h5 h4
  mul_finish

end Builtins.Float.Muldf3
