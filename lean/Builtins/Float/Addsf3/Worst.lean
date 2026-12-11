import Builtins.Witness
import Builtins.Float.Addsf3.Annot

/-!
# `__addsf3`: the worst-case input, run concretely

`addsf3Spec`'s bound, 87, is the longest path through the bytecode, and this module
shows that an input takes it, so the bound is tight. The path: no special case, `y`'s
exponent field `1` (its branch rejoins the main path), a subtraction whose difference
`z = 2^37` is the smallest a cancellation leaves, so that every step of the cancellation
path's normalization shifts (13, 6, 3, 2 and 1 places), and a subnormal result (the
exponent field `2 - 25` is negative), whose exit is the longest.

`faults_local` shows that the input `a = 0x01000000` (`2^-125`), `b = 0x80ffffff`
(`-(2^24 - 1)·2^-149`), given 86 CUs, runs out of them before it returns (the result is
`0x00000001`, the smallest subnormal): the kernel runs the model on it
(`runDepth_eq_runDepthV`, `decide +kernel`), on the code alone (`Code.addsf3.prog`, from
slot 0); `faults_at` moves the run to any program that holds the code. So `addsf3_not_cu86` (in
`Builtins/Float/Addsf3.lean`) refutes every bound below 87 (`Satisfies.refute_fault`).
`Builtins/Float/Subsf3/Worst.lean` does the same for `__subsf3`.
-/

open Sbpf

namespace Builtins.Float.Addsf3.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x01000000#64 0x80ffffff#64 0 0

/-- With 86 CUs the worst input runs out before it returns (the code alone, from slot 0). -/
theorem faults_local :
    (runRet Builtins.Generated.Code.addsf3.prog 300 (witnessAt 0 86)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 87 it returns the smallest subnormal. -/
example : (runRet Builtins.Generated.Code.addsf3.prog 300 (witnessAt 0 87)).isFault = false := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 86 CUs the worst input runs out before it returns, wherever a program holds the
code. -/
theorem faults_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.addsf3) :
    (runRet p 300 (witnessAt e 86)).isFault = true :=
  runRet_at_leaf (s := witnessAt 0 86) addsf3_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    faults_local trivial

end Builtins.Float.Addsf3.Worst
