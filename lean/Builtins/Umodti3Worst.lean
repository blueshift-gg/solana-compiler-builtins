import Builtins.Umodti3

/-!
# `__umodti3`: the bound's tightness, in the harness

`Builtins/Umodti3/General.lean`'s refutations (`umodti3_not_cu_252_at` and the others, which
explain the input) at the harness entry of `__umodti3` (`Builtins/Umodti3.lean`).
-/

open Sbpf Builtins.Umodti3

namespace Builtins

/-- The bound minus one fails: the worst-case input runs out of 252 CUs. -/
theorem umodti3_not_cu_252 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0)
      { Umodti3.spec with cuBound := fun _ => 252 } :=
  umodti3_not_cu_252_at _ _ umodti3_contains

/-- The bound of the earlier, weaker check (kept so that `proved.txt` loses no theorem):
a bound of 246 fails too. -/
theorem umodti3_not_cu_246 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0)
      { Umodti3.spec with cuBound := fun _ => 246 } :=
  umodti3_not_cu_246_at _ _ umodti3_contains

theorem umodti3_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "umodti3").getD 0)
      { umodti3Sem with post := umodti3PostPlusOne } :=
  umodti3_not_wrong_post_at _ _ umodti3_contains

end Builtins
