import Builtins.Witness
import Builtins.Contains
import Builtins.Generated.Code.Udivti3

/-!
# `__udivti3`: the worst-case input, run concretely

The input of `Builtins/Udivti3/General.lean` (`udivti3_not_cu_243_at`, which explains its
choice) as a call entry, and `faults_local`: given 243 CUs, one less than the bound, it runs
out of them before it returns. The kernel runs the model on it, on the code alone
(`Code.udivti3.prog`; `runDepth_eq_runDepthV`, `decide +kernel`); `faults_at` moves the run to
any program that holds the code (`runRet_at_leaf`). This module imports no proof, so that the
run stays under the memory budget.
-/

open Sbpf

namespace Builtins.Udivti3

/-- The code of `__udivti3` is a leaf: it stays in its slots and calls nothing. -/
theorem udivti3_leaf : Builtins.Generated.Code.udivti3.LeafOk := by leaf_ok

end Builtins.Udivti3

namespace Builtins.Udivti3.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs:
`n = 0xfffd074dbfa6d798_4e7d786a2af69fbf`, `d = 0x0000000040000007_7ffffffff047f4c1`. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu
    0x4e7d786a2af69fbf#64 0xfffd074dbfa6d798#64 0x7ffffffff047f4c1#64 0x0000000040000007#64

/-- With 243 CUs the worst input runs out before it returns (the code alone, from slot 0). -/
theorem faults_local :
    (runRet Builtins.Generated.Code.udivti3.prog 300 (witnessAt 0 243)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 243 CUs the worst input runs out before it returns, wherever a program holds the
code. -/
theorem faults_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.udivti3) :
    (runRet p 300 (witnessAt e 243)).isFault = true :=
  runRet_at_leaf (s := witnessAt 0 243) udivti3_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    faults_local trivial

end Builtins.Udivti3.Worst
