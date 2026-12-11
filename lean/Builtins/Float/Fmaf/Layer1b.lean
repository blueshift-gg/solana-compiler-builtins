import Builtins.Float.Fmaf.Layer1a

/-!
# `fmaf`, layer 1: the special-operand block (obligation)

The obligations of `fmafAnnot` (`Builtins/Float/Fmaf/Annot.lean`), one theorem each, and
`fmaf_impl`, which assembles them (`vcgen_sound_split`). Each runs its paths with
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

theorem vc_152 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 152) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  fmaf_inv hinv I152
  have hpre' : FrameOk s0 := hpre
  simp only [FrameOk] at hpre'
  -- (`obtain` on the bounds would unfold `Nat.le` on the region constants)
  have ⟨n, hreg⟩ := hpre'.1
  have h10 : 0x200001000 ≤ (s0.regs 10).toNat ∧ (s0.regs 10).toNat ≤ 0x200040000 := by
    have := hpre'.2
    simp only [mmStackStart, stackFrameSize, stackEnd, maxCallDepth] at this
    exact this
  clear hpre hpre'
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I195, ← hinv, hreg]
  all_goals clear hinv
  fmaf_close [fmafCold, fmafInf]

theorem vc_195 : CutVC Builtins.Generated.Code.fmaf.prog e₀ fmafImplSpec (fmafAnnot e₀) (e₀ + 195) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fmaf_inv hinv I195
  muldf3_exec [fmafAnnot, fmafImplSpec, fmafSpec, I36, ← hinv]
  all_goals clear hinv
  fmaf_close [fmafUnpack, fmafSig, fmafExp]

end Builtins.Float.Fmaf
