import Builtins.Float.Sqrtf.Annot

/-! # `sqrtf`, layer 1: the obligation of the join `e + 40`

The Newton steps, the correction and the packing from the join after the normalization
to the exit (`sqrtfAnnot`, `Builtins/Float/Sqrtf/Annot.lean`). -/

namespace Builtins.Float

open Sbpf

-- 4x headroom over the heartbeats the proof needs (Lean 4.36).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sqrtf_vc_40 :
    CutVC Generated.program sqrtfEntry sqrtfImplSpec (sqrtfAnnot sqrtfEntry) (sqrtfEntry + 40) := by
  vc_run [sqrtfImplSpec, sqrtfSpec, sqrtfEntry, sqrtfAnnot]
  sqrtf_close

end Builtins.Float
