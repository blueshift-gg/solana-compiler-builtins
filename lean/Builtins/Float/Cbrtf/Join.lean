import Builtins.Float.Cbrtf.Annot

/-! # `cbrtf`, layer 1: the obligation of the join `e + 42`

The straight-line tail from the join after the normalization to the exit
(`cbrtfAnnot`, `Builtins/Float/Cbrtf/Annot.lean`). -/

namespace Builtins.Float

open Sbpf

-- 4x headroom over the heartbeats the proof needs (Lean 4.36).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cbrtf_vc_42 :
    CutVC Generated.program cbrtfEntry cbrtfImplSpec (cbrtfAnnot cbrtfEntry) (cbrtfEntry + 42) := by
  vc_run [cbrtfImplSpec, cbrtfSpec, cbrtfEntry, cbrtfAnnot]
  cbrtf_close

end Builtins.Float
