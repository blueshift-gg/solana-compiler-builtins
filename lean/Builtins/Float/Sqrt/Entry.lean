import Builtins.Float.Sqrt.Annot

/-! # `sqrt`, layer 1: the entry obligation

From the entry to the exit of a special operand, or to the join `e + 39` after the
normalization (`sqrtAnnot`, `Builtins/Float/Sqrt/Annot.lean`). -/

namespace Builtins.Float

open Sbpf

-- 4x headroom over the heartbeats the proof needs (Lean 4.36).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_vc_entry :
    EntryVC Generated.program sqrtEntry sqrtImplSpec (sqrtAnnot sqrtEntry) := by
  vc_run [sqrtImplSpec, sqrtSpec, sqrtEntry, sqrtAnnot]
  sqrt_close

end Builtins.Float
