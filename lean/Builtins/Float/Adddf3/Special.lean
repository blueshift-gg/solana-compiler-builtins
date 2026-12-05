import Builtins.Float.Adddf3.Annot

/-! # `__adddf3`: the special cases, the operand order and `a`'s normalization

Obligations of `Adddf3.ann` (`Builtins/Float/Adddf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Adddf3/Layer1.lean`. The entry obligation (to `e + 17` or `e + 165`), the special cases `e + 165`, `e + 17 → e + 22 → e + 87`, and the vacuous `e + 319`. -/

open Sbpf
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Adddf3

-- Each obligation needs at most 200k heartbeats (Lean 4.36; `vc_165` the most, the others
-- under 100k); the cap leaves 4x headroom. One proof at a time (no parallel elaboration),
-- to bound the memory.
set_option maxHeartbeats 800000
set_option Elab.async false

/-- The entry to `e + 17` (no special case) or `e + 165` (the special cases). -/
theorem vc_entry : EntryVC Builtins.Generated.program e₀ adddf3ImplSpec (ann e₀) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec_entry
  add_close_entry

/-- `e + 165` to the special cases' `exit`s, or back to `e + 17` (unreachable: no special
case left). -/
theorem vc_165 : CutVC Builtins.Generated.program e₀ adddf3ImplSpec (ann e₀) (e₀ + 165) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close_entry

/-- `e + 17 → e + 22`: the swap. -/
theorem vc_17 : CutVC Builtins.Generated.program e₀ adddf3ImplSpec (ann e₀) (e₀ + 17) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addFinite]

/-- `e + 22 → e + 87`: the fields, `a`'s normalization. -/
theorem vc_22 : CutVC Builtins.Generated.program e₀ adddf3ImplSpec (ann e₀) (e₀ + 22) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addOrdered, normalizeExp, normalizeSig]

/-- `e + 319`, past the end of the function: invariant `False`. -/
theorem vc_319 : CutVC Builtins.Generated.program e₀ adddf3ImplSpec (ann e₀) (e₀ + 319) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  all_goals simp_all

end Builtins.Float.Adddf3
