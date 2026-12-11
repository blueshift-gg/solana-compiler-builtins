import Builtins.Float.Adddf3.Annot

/-! # `__adddf3`: the sum or difference, rounding and packing

Obligations of `Adddf3.ann` (`Builtins/Float/Adddf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Adddf3/Layer1.lean`. `e + 150 → e + 252 | e + 196`, `e + 196 → e + 252`, `e + 252 → e + 278` and `e + 278` to the `exit`. -/

open Sbpf
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Adddf3

-- Each obligation here needs under 100k heartbeats (Lean 4.36); the cap leaves 8x
-- headroom. One proof at a time (no parallel elaboration), to bound the memory.
set_option maxHeartbeats 800000
set_option Elab.async false

/-- `e + 150 → e + 252` (the sum and its carry) or `e + 196` (a difference). -/
theorem vc_150 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 150) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addAligned, alignedCost]

/-- `e + 196 → e + 252`: the difference (or the `+0` exit) and its renormalization. -/
theorem vc_196 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 196) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addAligned, subCost]

/-- `e + 252 → e + 278`: overflow to infinity (an `exit`) or the subnormal shift. -/
theorem vc_252 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 252) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [roundPack, roundPackCost]

/-- `e + 278` to the `exit`: packing and rounding. -/
theorem vc_278 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 278) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [pack, packCost]

end Builtins.Float.Adddf3
