import Builtins.Float.Fmaf.Layer1b

/-!
# `fmaf`, layer 1: the bytecode computes `fmafImpl`

The obligations of `fmafAnnot` (`Builtins/Float/Fmaf/Annot.lean`), one theorem each, and
`fmaf_impl_local`, which assembles them (`vcgen_sound_split`) on the code alone
(`Builtins.Generated.Code.fmaf.prog`, from slot 0), and `fmaf_impl_at`, which moves it to any
program that holds the code. Each runs its paths with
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

theorem vc_109 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 109) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fmaf_inv hinv I109
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I117, ← hinv]
  all_goals clear hinv
  fmaf_close [fmafNorm2, fmafStep1]

theorem vc_117 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 117) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fmaf_inv hinv I117
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, ← hinv]
  all_goals clear hinv
  fmaf_close [fmafRound]

/-- The slot after the function's last `goto` (`e + 229`): invariant `False`, so the
symbolic run of that `goto`'s dead fall-through stops here. -/
theorem vc_230 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 230) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, fmafAnnot] at hinv

/-- Layer 1: the bytecode computes `fmafImpl r1 r2 r3` within 165 CUs. -/
theorem fmaf_impl_local : Satisfies Builtins.Generated.Code.fmaf.prog 0 fmafImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, fmafAnnot]; decide) @vc_entry
    ⟨@vc_36, @vc_61, @vc_82, @vc_86, @vc_109, @vc_117, @vc_152, @vc_195,
      @vc_230⟩

/-- Layer 1, wherever a program holds the code. -/
theorem fmaf_impl_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.fmaf) :
    Satisfies p e fmafImplSpec :=
  fmaf_impl_local.at_leaf fmaf_leaf h (by pc_free)

end Builtins.Float.Fmaf
