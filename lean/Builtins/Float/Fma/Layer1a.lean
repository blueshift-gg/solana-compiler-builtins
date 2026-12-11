import Builtins.Float.Fma.Annot

/-!
# `fma`, layer 1: the entry (obligation)

The entry obligation of `fmaAnnot` (`Builtins/Float/Fma/Annot.lean`), to the special
operands (`e + 21`) or, for normal ones, to the product (`e + 88`), spilling the sign word to
the frame (`r10 - 8`), so its state needs the frame's facts (`FrameOk`: the memory regions
and `r10`'s range), which its `muldf3_exec` uses. One obligation per module, to bound each
one's memory; `fma_impl` (`Layer1.lean`) assembles them (`vcgen_sound_split`).
-/

namespace Builtins.Float.Fma

open Sbpf

set_option linter.unusedSimpArgs false
-- Each obligation elaborates in seconds (Lean 4.36); the caps leave ample headroom, so that
-- a toolchain or tactic regression fails fast instead of hanging. One proof at a time.
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem vc_entry : EntryVC Builtins.Generated.Code.fma.prog e₀ fmaImplSpec (fmaAnnot e₀) := by
  simp only [Sbpf.EntryVC, Sbpf.reduceClosedGetD]
  intro s0 hpre _
  have hpre' : FrameOk s0 := hpre
  simp only [FrameOk] at hpre'
  -- (`obtain` on the bounds would unfold `Nat.le` on the region constants)
  have ⟨n, hreg⟩ := hpre'.1
  have h10 : 0x200001000 ≤ (s0.regs 10).toNat ∧ (s0.regs 10).toNat ≤ 0x200040000 := by
    have := hpre'.2
    simp only [mmStackStart, stackFrameSize, stackEnd, maxCallDepth] at this
    exact this
  clear hpre hpre'
  muldf3_exec [fmaAnnot, fmaImplSpec, fmaSpec, I21, I88, res, fmaImpl, hreg]
  fma_close

end Builtins.Float.Fma
