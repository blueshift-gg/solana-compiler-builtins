import Builtins.Udivti3

/-!
# `__udivti3`: the bound's tightness, in the harness

`Builtins/Udivti3/General.lean`'s refutations (`udivti3_not_cu_243_at` and the others, which
explain the input) at the harness entry of `__udivti3` (`Builtins/Udivti3.lean`).
-/

open Sbpf Builtins.Udivti3

namespace Builtins

/-- The bound minus one fails: the worst-case input runs out of 243 CUs. -/
theorem udivti3_not_cu_243 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0)
      { Udivti3.spec with cuBound := fun _ => 243 } :=
  udivti3_not_cu_243_at _ _ udivti3_contains

/-- The bound of the earlier, weaker check (kept so that `proved.txt` loses no theorem):
a bound of 240 fails too. -/
theorem udivti3_not_cu_240 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0)
      { Udivti3.spec with cuBound := fun _ => 240 } :=
  udivti3_not_cu_240_at _ _ udivti3_contains

theorem udivti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "udivti3").getD 0)
      { udivti3Sem with post := udivti3PostPlusOne } :=
  udivti3_not_wrong_post_at _ _ udivti3_contains

end Builtins
