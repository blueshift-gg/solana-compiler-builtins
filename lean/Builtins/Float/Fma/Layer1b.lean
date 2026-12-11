import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the sum, the normalization and the rounding (obligations)

The obligations of `fmaAnnot` (`Builtins/Float/Fma/Annot.lean`) from the sum (`e + 225`) on,
one theorem each. Each runs its paths with `muldf3_exec` (the symbolic execution of
`vc_run`, with `__muldf3`'s simprocs for `goto`s and shifts by a register), the invariant's
equation `fmaImpl a b c = stage …` rewriting the post and the next invariant into an
equation between the bytecode's terms and the next stage, then `fma_close` unfolds the stage
and matches the two sides path by path.
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_225 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 225) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I225
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I238, ← hinv]
  all_goals clear hinv
  fma_close [fmaSum]

theorem vc_238 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 238) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I238
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I269, I406, ← hinv]
  all_goals clear hinv
  fma_close [fmaNorm]

theorem vc_261 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 261) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I238
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I269, I406, ← hinv]
  all_goals clear hinv
  fma_close [fmaNorm]

theorem vc_269 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 269) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I269
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I284, ← hinv]
  all_goals clear hinv
  fma_close [fmaSteps, fmaStep2, fmaStep1]

theorem vc_284 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 284) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I284
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, ← hinv]
  all_goals clear hinv
  fma_close [fmaRound]

theorem vc_406 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 406) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I406
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I431, ← hinv]
  all_goals clear hinv
  fma_close [fmaColdNorm, fmaCS1, fmaCS2, fmaCS3]

theorem vc_431 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 431) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I431
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I269, ← hinv]
  all_goals clear hinv
  fma_close [fmaFunnel]

/-- The slot after the function's last `goto` (`e + 452`): invariant `False`, so the
symbolic run of that `goto`'s dead fall-through stops here. -/
theorem vc_453 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 453) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, fmaAnnot] at hinv

end Builtins.Float.Fma
