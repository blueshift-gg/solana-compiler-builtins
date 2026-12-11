import Builtins.Float.Mulsf3.Annot

/-!
# `__mulsf3`, layer 1: the obligations of `e + 99`, `e + 117` and `e + 161`

The obligations of `mulsf3Annot` (`Builtins/Float/Mulsf3/Annot.lean`) from the binary
search on: `e + 99` (to the join `e + 117`; the infeasible path through all five steps is
refuted by `omega` from `0 < m`), `e + 117` (to the exits) and `e + 161` (invariant
`False`). The entry's and `e + 40`'s are in `Builtins/Float/Mulsf3/Entry.lean`. Each runs its paths with `mulsf_exec`, the previous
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
theorem mulsf_vc_99 : CutVC Generated.program mulsf3Entry mulsf3ImplSpec
    (mulsf3Annot mulsf3Entry) (mulsf3Entry + 99) := by
  simp only [CutVC, mulsf3Entry, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mulsf_inv hinv
  have hI := hinv.1
  have hm := hinv.2
  clear hinv
  mulsf_exec [mulsf3Annot, ← hI]
  mulsf_finish [mulsfFrom99, mulsfNorm, mulsfStep]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
theorem mulsf_vc_117 : CutVC Generated.program mulsf3Entry mulsf3ImplSpec
    (mulsf3Annot mulsf3Entry) (mulsf3Entry + 117) := by
  simp only [CutVC, mulsf3Entry, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mulsf_inv hinv
  mulsf_exec [mulsf3Annot, ← hinv]
  mulsf_finish [mulsfFrom117, mulsfFin, mulsfSubHT, mulsfSub, mulsfRnd]

/-- The slot after the last `goto`: its invariant is `False`. -/
theorem mulsf_vc_161 : CutVC Generated.program mulsf3Entry mulsf3ImplSpec
    (mulsf3Annot mulsf3Entry) (mulsf3Entry + 161) := by
  simp only [CutVC, mulsf3Entry, Sbpf.reduceClosedGetD]
  intro s0 _ _ s hinv
  mulsf_inv hinv


end Builtins.Float
