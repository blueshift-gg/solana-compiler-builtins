import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__muldf3`: the worst-case input, run concretely

`muldf3Spec`'s bound, 195, is the cost of the worst feasible path, and it is tight:
`faults` shows that `a = b = 0x0000000000000001` (the smallest subnormal, squared: `+0`),
given 194 CUs, runs out of them before it returns (the kernel runs the model on it,
`runDepth_eq_runDepthV`, `decide +kernel`), so `muldf3_not_cu194` (in
`Builtins/Float/Muldf3.lean`) refutes every bound below 195 (`Satisfies.refute_fault`),
while `muldf3_impl` proves 195 for every input.

The longest syntactic path (221 CUs) is not feasible: it combines the two
subnormal-operand normalizations (`leading_zeros` of `a` at `e + 167 .. e + 214` and of
`b` at `e + 224 .. e + 269`) with the subnormal-result shift and its sticky bit. Two
subnormal operands have exponent contributions `Xa, Xb ∈ [-51, 0]`, so the product's
biased exponent is `Xa + Xb - 1023 ≤ -1022` (at most one more): the shift `1 - E` is at
least 1023, and the path takes the early `±0` return instead (`muldf3RoundFinite`). With
one subnormal operand the normalization of the other is skipped. The worst path is two
subnormal operands whose product's high word is below `2^52` (the one-bit normalization
of the 128-bit product), then the flush to `±0`: 195 CUs. This argument is proved by the
layer-1 annotation (`Builtins/Float/Muldf3/Annot.lean`): its variants are split by
whether both operands are subnormal (`bothSub`), the invariants carry the exponent and
`scale` ranges under `bothSub`, and `Builtins/Float/Muldf3/Flush.lean` proves the two bit
facts (`expOf_eq_zero_of_abs_lt`, `flush_of`).
-/

open Sbpf

namespace Builtins.Float.Muldf3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "muldf3").getD 0) cu 0x1#64 0x1#64 0 0

/-- With 194 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 194)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float.Muldf3.Worst
