import Builtins.Float.Fmaf.Annot

/-!
# `fmaf`, layer 1: the entry and the sum (obligations)

The obligations of `fmafAnnot` (`Builtins/Float/Fmaf/Annot.lean`), one theorem each, in three modules (this one, `Layer1b.lean` and `Layer1.lean`, to bound each one's memory);
`fmaf_impl` (`Layer1.lean`) assembles them (`vcgen_sound_split`). Each runs its paths with
`muldf3_exec` (the symbolic execution of `vc_run`, with `__muldf3`'s simprocs for `goto`s
and shifts by a register), the invariant's equation `fmafImpl a b c = stage …` rewriting
the post and the next invariant into an equation between the bytecode's terms and the
next stage, then `fmaf_close` unfolds the stage and matches the two sides path by path.
-/

namespace Builtins.Float.Fmaf

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_entry : EntryVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) := by
  simp only [Sbpf.EntryVC, Sbpf.reduceClosedGetD]
  intro s0 _ _
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I36, I152, res, fmafImpl]
  fmaf_close

theorem vc_36 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 36) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fmaf_inv hinv I36
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I61, I82, ← hinv]
  all_goals clear hinv
  fmaf_close [fmafMain, fmafSum, fmafJam]

theorem vc_61 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 61) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fmaf_inv hinv I61
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I86, ← hinv]
  all_goals clear hinv
  fmaf_close [fmafSub]

theorem vc_82 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 82) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fmaf_inv hinv I82
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I86, ← hinv]
  all_goals clear hinv
  fmaf_close [fmafAdd]

theorem vc_86 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 86) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fmaf_inv hinv I86
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I109, ← hinv]
  all_goals clear hinv
  fmaf_close [fmafNorm, fmafStep15, fmafStep8, fmafStep4]

end Builtins.Float.Fmaf
