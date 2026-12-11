import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the product (obligations)

The obligations of `fmaAnnot`'s cut points `e + 88` (`Builtins/Float/Fma/Annot.lean`): the
106-bit product from 32-bit halves, to the alignment (`e + 117`), and `e + 117`: the choice
of the operand to shift (`e + 142` or `e + 118`); the sign word stays in the frame.
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_88 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 88) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I88
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I117, ← hinv]
  all_goals clear hinv
  fma_close [fmaMain]

theorem vc_117 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 117) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I117
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I118, I142, ← hinv]
  all_goals clear hinv
  fma_close [fmaAlign]

end Builtins.Float.Fma
