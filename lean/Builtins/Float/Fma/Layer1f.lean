import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the alignment of `z` (obligation)

The obligation of `fmaAnnot`'s cut point `e + 179` (`Builtins/Float/Fma/Annot.lean`): `z`
shifted right by `d = D - 1022 ≥ 0`, to the sum (`e + 225`).
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_179 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 179) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I179
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I225, ← hinv]
  all_goals clear hinv
  fma_close [fmaAlignQ, Fmaf.fmafJam]

end Builtins.Float.Fma
