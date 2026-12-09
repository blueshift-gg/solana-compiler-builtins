import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__adddf3`: the worst-case input, run concretely

`adddf3Spec`'s bound, 237, is the most expensive feasible path, and this module shows it
is attained, so the bound is tight. The longest path through the bytecode, counted
syntactically, is 251 CUs; it is not feasible, for two reasons:

* It enters the special-case block (`e + 165 .. e + 318`, 12 instructions on that path)
  and falls out of it back to the finite path (`e + 318`, `goto e + 17`). The block is
  entered when an operand's magnitude is `0` or at least `inf_rep`, and it returns for
  each such magnitude (NaN, infinity, zero); falling through needs a magnitude that is
  neither, which the entry test excludes. So a feasible path has at most
  `251 - 12 = 239` CUs.
* The 239-CU path normalizes both operands (both subnormal: `e + 34 .. e + 87` and
  `e + 89 .. e + 141`) and rounds an exact tie (`round_guard_sticky = 4`,
  `e + 290 .. e + 294`, 2 instructions more than any other rounding). Two subnormal
  operands are multiples of `2^-1074`, and so is their sum or difference, which is then
  representable exactly: the 3 guard bits of the result are `0`, never a tie. A path
  that skips one of the two normalizations is shorter by about 50 CUs.

Both are proved, in the layer-1 annotation (`Builtins/Float/Adddf3/Annot.lean`), whose
variants are the CU cost of each stage of the transcription
(`Builtins/Float/Adddf3/Cost.lean`): the fall-through path contradicts the entry test
(`vc_165`), and `finiteCost_le` (`Builtins/Float/Adddf3/CostBound.lean`) proves the
stage costs at most 223 from `e + 17` on finite nonzero operands, the second point being
`normalizedCost_exact` (the difference of two subnormal operands stays a multiple of
`2^(4 - X)` at its exponent `X` through the alignment, the renormalization and the
subnormal shift, so `packCost` is 13, not 15).

The most expensive feasible path is therefore `251 - 14 = 237` CUs: two subnormal
operands of opposite signs and different exponents, `b`'s significand aligned without
lost bits, a difference below `2^55` renormalized through the `leading_zeros` sequence,
the subnormal-result shift without lost bits, and an exact result.

`faults` shows that the input `a = 0x0008000000000001` (`(2^51 + 1)·2^-1074`),
`b = 0x8004000000000000` (`-2^50·2^-1074`), given 236 CUs, runs out of them before it
returns (the result is `0x0004000000000001`): the kernel runs the model on it
(`runDepth_eq_runDepthV`, `decide +kernel`). So `adddf3_not_cu236` (in
`Builtins/Float/Adddf3.lean`) refutes every bound below 237 (`Satisfies.refute_fault`).
`Builtins/Float/Subdf3/Worst.lean` does the same for `__subdf3`.
-/

open Sbpf

namespace Builtins.Float.Adddf3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "adddf3").getD 0) cu
    0x0008000000000001#64 0x8004000000000000#64 0 0

/-- With 236 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 236)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float.Adddf3.Worst
