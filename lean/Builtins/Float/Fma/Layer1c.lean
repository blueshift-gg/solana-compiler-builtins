import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the special operands (obligations)

The obligations of `fmaAnnot`'s cut points (`Builtins/Float/Fma/Annot.lean`) in the special
operands: `e + 21`, the tests for an infinite or NaN operand (to `e + 321` and `e + 447`), for a
zero factor (to `e + 358`) and the unpacking of the factors, spilling `|z|`, their fractions
and flags and `mb` to the frame (so its state needs the frame's facts, `FrameOk`), to
`e + 372` (`z = ±0`) or `e + 80` (the unpacking of `z`); `e + 321` (an infinite or NaN factor),
`e + 447` (finite factors, an infinite or NaN `z`) and `e + 358` (a zero product, reading `|z|`
back from the frame), each an `exit`.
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
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I321, I447, I358, I80, I372, ← hinv, hreg]
  all_goals clear hinv
  fma_close [fmaCold, fmaFin]

theorem vc_321 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 321) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I321
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, ← hinv]
  all_goals clear hinv
  fma_close [fmaInf]

theorem vc_447 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 447) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I447
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, ← hinv]
  all_goals clear hinv
  fma_close [fmaZSpec]

theorem vc_358 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 358) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  fma_inv hinv I358
  have hpre' : FrameOk s0 := hpre
  simp only [FrameOk] at hpre'
  -- (`obtain` on the bounds would unfold `Nat.le` on the region constants)
  have ⟨n, hreg⟩ := hpre'.1
  have h10 : 0x200001000 ≤ (s0.regs 10).toNat ∧ (s0.regs 10).toNat ≤ 0x200040000 := by
    have := hpre'.2
    simp only [mmStackStart, stackFrameSize, stackEnd, maxCallDepth] at this
    exact this
  clear hpre hpre'
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, ← hinv, hreg]
  all_goals clear hinv
  fma_close [fmaZeroP]

end Builtins.Float.Fma
