import Builtins.Float.Adddf3.Annot
import Builtins.Float.Adddf3.CostBound

/-! # `__adddf3`: the special cases, the operand order and `a`'s normalization

Obligations of `Adddf3.ann` (`Builtins/Float/Adddf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Adddf3/Layer1.lean`. The entry obligation (to `e + 17` or `e + 165`), the special cases `e + 165`, `e + 17 → e + 22 → e + 87`, and the vacuous `e + 318`.

The entry's CU obligation on the path to `e + 17` is `14 + finiteCost a b ≤ 237`, closed by
`finiteCost_le` (`Builtins/Float/Adddf3/CostBound.lean`) with the entry test's path
conditions (`entry_cost`). -/

open Sbpf
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Adddf3

-- Each obligation needs at most 200k heartbeats (Lean 4.36; `vc_165` the most, the others
-- under 100k); the cap leaves 4x headroom. One proof at a time (no parallel elaboration),
-- to bound the memory.
set_option maxHeartbeats 800000
set_option Elab.async false

-- `entry_cost`: `finiteCost_le`, its hypotheses (neither magnitude is `0` nor at least
-- `inf_rep`) from the entry test's path conditions.
macro_rules
  | `(tactic| entry_cost) => `(tactic| (
      refine Nat.le_trans (Nat.add_le_add_left (finiteCost_le _ _ ?_ ?_) 14) (by decide) <;>
        (simp only [infRep, absMask] at *; bv_omega)))

/-- The entry to `e + 17` (no special case) or `e + 165` (the special cases). -/
theorem vc_entry : EntryVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec_entry
  add_close_entry

/-- `e + 165` to the special cases' `exit`s, or back to `e + 17` (unreachable: no special
case left, which contradicts `I165`; so that path pays no CUs). -/
theorem vc_165 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 165) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close_entry

/-- `e + 17 → e + 22`: the swap. -/
theorem vc_17 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 17) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addFinite, finiteCost]

/-- `e + 22 → e + 87`: the fields, `a`'s normalization. -/
theorem vc_22 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 22) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  add_close [addOrdered, normalizeExp, normalizeSig, orderedCost]

/-- `e + 318`, past the end of the function: invariant `False`. -/
theorem vc_318 : CutVC Builtins.Generated.Code.adddf3.prog e₀ adddf3ImplSpec (ann e₀) (e₀ + 318) := by
  vc_goal [adddf3ImplSpec, ann]
  add_exec
  all_goals simp_all

end Builtins.Float.Adddf3
