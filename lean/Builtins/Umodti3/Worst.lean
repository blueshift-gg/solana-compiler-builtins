import Builtins.Witness
import Builtins.Contains
import Builtins.Generated.Code.Umodti3

/-!
# `__umodti3`: the worst-case input, run concretely

The input of `Builtins/Umodti3/General.lean` (`umodti3_not_cu_252_at`, which explains its
choice) as a call entry, and `faults_local`: given 252 CUs, one less than the bound, it runs
out of them before it returns. The kernel runs the model on it, on the code alone
(`Code.umodti3.prog`; `runDepth_eq_runDepthV`, `decide +kernel`); `faults_at` moves the run to
any program that holds the code (`runRet_at_leaf`). This module imports no proof, so that the
run stays under the memory budget.
-/

open Sbpf

namespace Builtins.Umodti3

/-- The code of `__umodti3` is a leaf: it stays in its slots and calls nothing. -/
theorem umodti3_leaf : Builtins.Generated.Code.umodti3.LeafOk := by leaf_ok

end Builtins.Umodti3

namespace Builtins.Umodti3.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs:
`n = 0xfffffffcbfffffea_2dcb06df307619a0`, `d = 0x0000000040000000_7ffffffd1ca4f0db`. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu
    0x2dcb06df307619a0#64 0xfffffffcbfffffea#64 0x7ffffffd1ca4f0db#64 0x0000000040000000#64

/-- With 252 CUs the worst input runs out before it returns (the code alone, from slot 0). -/
theorem faults_local :
    (runRet Builtins.Generated.Code.umodti3.prog 300 (witnessAt 0 252)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 252 CUs the worst input runs out before it returns, wherever a program holds the
code. -/
theorem faults_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.umodti3) :
    (runRet p 300 (witnessAt e 252)).isFault = true :=
  runRet_at_leaf (s := witnessAt 0 252) umodti3_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    faults_local trivial

end Builtins.Umodti3.Worst
