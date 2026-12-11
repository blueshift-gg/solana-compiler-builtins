import Builtins.Float.Sqrt.Annot

/-! # `sqrt`, layer 1: the obligations of `e + 39` and `e + 56`

The Newton steps from the join after the normalization to `e + 56`, and the Karatsuba
step and the rounding from there to the exit (`sqrtAnnot`,
`Builtins/Float/Sqrt/Annot.lean`). -/

namespace Builtins.Float

open Sbpf

-- 4x headroom over the heartbeats the proof needs (Lean 4.36).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_vc_39 :
    CutVC Generated.program sqrtEntry sqrtImplSpec (sqrtAnnot sqrtEntry) (sqrtEntry + 39) := by
  vc_run [sqrtImplSpec, sqrtSpec, sqrtEntry, sqrtAnnot]
  sqrt_close

-- 4x headroom over the heartbeats the proof needs (Lean 4.36).
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_vc_56 :
    CutVC Generated.program sqrtEntry sqrtImplSpec (sqrtAnnot sqrtEntry) (sqrtEntry + 56) := by
  vc_run [sqrtImplSpec, sqrtSpec, sqrtEntry, sqrtAnnot]
  sqrt_close

end Builtins.Float
