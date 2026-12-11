import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the sum, the normalization and the rounding (obligations)

The obligations of `fmaAnnot` (`Builtins/Float/Fma/Annot.lean`) from the sign word's reload
(`e + 188`, which needs the frame's facts, `FrameOk`, for the load) on, one theorem each. Each runs its paths with `muldf3_exec` (the symbolic
execution of `vc_run`, with `__muldf3`'s simprocs for `goto`s and shifts by a register), the
invariant's equation `fmaImpl a b c = stage …` rewriting the post and the next invariant
into an equation between the bytecode's terms and the next stage, then `fma_close` unfolds
the stage and matches the two sides path by path.
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_188 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 188) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  fma_inv hinv I188
  have hpre' : FrameOk s0 := hpre
  simp only [FrameOk] at hpre'
  -- (`obtain` on the bounds would unfold `Nat.le` on the region constants)
  have ⟨n, hreg⟩ := hpre'.1
  have h10 : 0x200001000 ≤ (s0.regs 10).toNat ∧ (s0.regs 10).toNat ≤ 0x200040000 := by
    have := hpre'.2
    simp only [mmStackStart, stackFrameSize, stackEnd, maxCallDepth] at this
    exact this
  clear hpre hpre'
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I213, ← hinv, hreg]
  all_goals clear hinv
  fma_close [fmaSum]

theorem vc_213 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 213) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I213
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I221, I284, ← hinv]
  all_goals clear hinv
  fma_close [fmaNorm]

theorem vc_221 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 221) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I221
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I236, ← hinv]
  all_goals clear hinv
  fma_close [fmaSteps, fmaStep2, fmaStep1]

theorem vc_236 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 236) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I236
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, ← hinv]
  all_goals clear hinv
  fma_close [fmaRound]

theorem vc_284 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 284) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I284
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I310, ← hinv]
  all_goals clear hinv
  fma_close [fmaColdNorm, fmaCS1, fmaCS2, fmaCS3]

theorem vc_310 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 310) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I310
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I221, ← hinv]
  all_goals clear hinv
  fma_close [fmaFunnel]

/-- The slot after the function's last `goto` (`e + 397`): invariant `False`, so the
symbolic run of that `goto`'s dead fall-through stops here. -/
theorem vc_398 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 398) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, fmaAnnot] at hinv

end Builtins.Float.Fma
