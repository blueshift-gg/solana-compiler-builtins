import Builtins.Float.Adddf3.Annot

/-! # `__adddf3`: `b`'s normalization and the alignment

Obligations of `Adddf3.ann` (`Builtins/Float/Adddf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Adddf3/Layer1.lean`. `e + 87 → e + 142` and `e + 142 → e + 150`. -/

open Sbpf
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Adddf3

-- Each obligation here needs under 100k heartbeats (Lean 4.36); the cap leaves 8x
-- headroom. One proof at a time (no parallel elaboration), to bound the memory.
set_option maxHeartbeats 800000
set_option Elab.async false

/-- `e + 87 → e + 142`: `b`'s normalization. -/
theorem vc_87 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 87) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addB, normalizeExp, normalizeSig, bCost]

/-- `e + 142 → e + 150`: the guard bits and the alignment of `b`'s significand. -/
theorem vc_142 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 142) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addNormalized, alignSig, or_shl3, normalizedCost, alignCost]

end Builtins.Float.Adddf3
