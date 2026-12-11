import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the special operands (obligation)

The obligation of `fmaAnnot`'s cut point `e + 21` (`Builtins/Float/Fma/Annot.lean`): the
NaN, infinite and zero operands, each an `exit`, else to the unpacking (`e + 344`). It
spills `eb`, `ec`, `|c|`, `b ^ a` and `z`'s sign bit to the frame and reads some back, so its
state needs the frame's facts (`FrameOk`).
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_21 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 21) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  fma_inv hinv I21
  have hpre' : FrameOk s0 := hpre
  simp only [FrameOk] at hpre'
  -- (`obtain` on the bounds would unfold `Nat.le` on the region constants)
  have ⟨n, hreg⟩ := hpre'.1
  have h10 : 0x200001000 ≤ (s0.regs 10).toNat ∧ (s0.regs 10).toNat ≤ 0x200040000 := by
    have := hpre'.2
    simp only [mmStackStart, stackFrameSize, stackEnd, maxCallDepth] at this
    exact this
  clear hpre hpre'
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I344, ← hinv, hreg]
  all_goals clear hinv
  fma_close [fmaCold]

end Builtins.Float.Fma
