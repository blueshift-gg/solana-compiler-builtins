import Builtins.Float.Cbrtf.Annot

/-! # `cbrtf`, layer 1: the entry obligation

From the entry to the exit of a special operand, or to the join `e + 42` after the
normalization (`cbrtfAnnot`, `Builtins/Float/Cbrtf/Annot.lean`). -/

namespace Builtins.Float

open Sbpf

-- 4x headroom over the heartbeats the proof needs (Lean 4.36).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem cbrtf_vc_entry :
    EntryVC Generated.program cbrtfEntry cbrtfImplSpec (cbrtfAnnot cbrtfEntry) := by
  vc_run [cbrtfImplSpec, cbrtfSpec, cbrtfEntry, cbrtfAnnot]
  cbrtf_close

end Builtins.Float
