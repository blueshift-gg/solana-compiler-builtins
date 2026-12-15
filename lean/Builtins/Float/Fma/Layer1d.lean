import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the product (obligations)

The obligations of `fmaAnnot`'s cut points `e + 125` (`Builtins/Float/Fma/Annot.lean`): the
106-bit product from 32-bit halves, to the alignment (`e + 154`), and `e + 154`: the choice
of the operand to shift (`e + 179` or `e + 155`).
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_125 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 125) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I125
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I154, ← hinv]
  all_goals clear hinv
  fma_close [fmaMain]

theorem vc_154 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 154) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I154
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I155, I179, ← hinv]
  all_goals clear hinv
  fma_close [fmaAlign]

end Builtins.Float.Fma
