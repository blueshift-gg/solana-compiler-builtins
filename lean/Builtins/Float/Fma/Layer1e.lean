import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the unpacking of `z` and the product for `z = ±0` (obligations)

The obligations of `fmaAnnot`'s cut points `e + 80` and `e + 372`
(`Builtins/Float/Fma/Annot.lean`), which read `mb` from the frame (`FrameOk`): `e + 80`, the
unpacking of a nonzero `z`, to the product (`e + 125`); `e + 372`, `z = ±0`: the product,
which is the sum, to the top word's test (`e + 403`), and `e + 403`: that test (to the steps, `e + 269`, or
`e + 406`).
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_80 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 80) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  fma_inv hinv I80
  have hpre' : FrameOk s0 := hpre
  simp only [FrameOk] at hpre'
  -- (`obtain` on the bounds would unfold `Nat.le` on the region constants)
  have ⟨n, hreg⟩ := hpre'.1
  have h10 : 0x200001000 ≤ (s0.regs 10).toNat ∧ (s0.regs 10).toNat ≤ 0x200040000 := by
    have := hpre'.2
    simp only [mmStackStart, stackFrameSize, stackEnd, maxCallDepth] at this
    exact this
  clear hpre hpre'
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I125, ← hinv, hreg]
  all_goals clear hinv
  fma_close [fmaUnpackZ]

theorem vc_372 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 372) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _ s hinv
  fma_inv hinv I372
  have hpre' : FrameOk s0 := hpre
  simp only [FrameOk] at hpre'
  -- (`obtain` on the bounds would unfold `Nat.le` on the region constants)
  have ⟨n, hreg⟩ := hpre'.1
  have h10 : 0x200001000 ≤ (s0.regs 10).toNat ∧ (s0.regs 10).toNat ≤ 0x200040000 := by
    have := hpre'.2
    simp only [mmStackStart, stackFrameSize, stackEnd, maxCallDepth] at this
    exact this
  clear hpre hpre'
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I238, ← hinv, hreg]
  all_goals clear hinv
  fma_close [fmaZ0]

theorem vc_403 : CutVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) (e₀ + 403) := by
  simp only [Sbpf.CutVC, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  fma_inv hinv I238
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I269, I406, ← hinv]
  all_goals clear hinv
  fma_close [fmaNorm]

end Builtins.Float.Fma
