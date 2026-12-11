import Builtins.Float.Mulsf3.Annot

/-!
# `__mulsf3`, layer 1: the obligations of the entry and of `e + 40`

The obligations of `mulsf3Annot` (`Builtins/Float/Mulsf3/Annot.lean`), one theorem each:
here the entry (to the exits of two normal operands, or to `e + 40`) and `e + 40` (the
special operands' exits, or `e + 99`); `e + 99`, `e + 117` and `e + 161` are in
`Builtins/Float/Mulsf3/Norm.lean` (two modules, to keep each one's peak memory down). Each runs its paths with `mulsf_exec`, the previous
invariant's equation among the lemmas (so the post's `mulsf3Impl` becomes the stage of the
transcription that invariant names), and closes them with `mulsf_finish`.
-/

namespace Builtins.Float

open Sbpf

-- Each obligation elaborates in a few seconds (Lean 4.36); the heartbeat caps leave ample
-- headroom, so that a toolchain or tactic regression fails fast instead of hanging. One
-- theorem after the other, to keep the peak memory down.
set_option Elab.async false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem mulsf_vc_entry :
    EntryVC Generated.program mulsf3Entry mulsf3ImplSpec (mulsf3Annot mulsf3Entry) := by
  simp only [EntryVC, mulsf3Entry, Sbpf.reduceClosedGetD]
  intro s0 _ _
  mulsf_exec [mulsf3Annot]
  mulsf_finish [mulsf3Impl, mulsfHot, mulsfFin, mulsfHotHT, mulsfSub, mulsfRnd, Sbpf.and_mask8]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem mulsf_vc_40 : CutVC Generated.program mulsf3Entry mulsf3ImplSpec
    (mulsf3Annot mulsf3Entry) (mulsf3Entry + 40) := by
  simp only [CutVC, mulsf3Entry, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mulsf_inv hinv
  have hI := hinv.1
  have hE := hinv.2
  clear hinv
  mulsf_exec [mulsf3Annot, ← hI]
  mulsf_finish [mulsfSpecial, mulsfSubn]

end Builtins.Float
