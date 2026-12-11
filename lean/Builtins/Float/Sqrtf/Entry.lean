import Builtins.Float.Sqrtf.Annot

/-! # `sqrtf`, layer 1: the entry obligation

From the entry to the exit of a special operand, or to the join `e + 40` after the
normalization (`sqrtfAnnot`, `Builtins/Float/Sqrtf/Annot.lean`). -/

namespace Builtins.Float

open Sbpf

-- 4x headroom over the heartbeats the proof needs (Lean 4.36).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sqrtf_vc_entry :
    EntryVC Generated.program sqrtfEntry sqrtfImplSpec (sqrtfAnnot sqrtfEntry) := by
  vc_run [sqrtfImplSpec, sqrtfSpec, sqrtfEntry, sqrtfAnnot]
  sqrtf_close

end Builtins.Float
