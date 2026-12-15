import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the alignment of the product (obligation)

The obligation of `fmaAnnot`'s cut point `e + 155` (`Builtins/Float/Fma/Annot.lean`): the
product shifted right by `k = 1022 - D ≥ 1`, to the sum (`e + 225`).
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_155 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 155) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I155
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I225, ← hinv]
  all_goals clear hinv
  fma_close [fmaAlignP, Fmaf.fmafJam]

end Builtins.Float.Fma
