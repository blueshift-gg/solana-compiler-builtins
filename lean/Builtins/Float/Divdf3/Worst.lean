import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__divdf3`: the worst-case input, run concretely

`divdf3Spec`'s bound (197) is the cost of the worst feasible path, and this module shows
it is tight. The longest path through the bytecode, counted syntactically, is 208 CUs,
but it is not feasible: it combines the two subnormal-operand normalizations
(`e + 60 .. e + 112` and `e + 115 .. e + 167`) with the subnormal-result rounding
(`shift = 3 - exponent`, `e + 205 .. e + 211`, and `e + 240`) and an exact tie
(`remainder = 0` with `discarded = halfway`, `e + 244 .. e + 247`). Two subnormal operands
give an exponent `1022 + Xa - Xb ≥ 971` (`Xa, Xb ∈ [-51, 0]`), so a normal result
(8 CUs fewer), and a normal result is never an exact tie: `Q = ⌊N·2^54/D⌋` with
`N·2^54 mod D = 0` is a multiple of `2^(54 - 52) = 4` (the odd part of `D` divides `N`),
so `Q mod 4 ≠ 2` (3 CUs fewer). With at most one subnormal operand, one normalization
costs 48 CUs less, at most 160 in all. The most expensive feasible path is therefore
`208 - 11 = 197` CUs: two subnormal operands, `numerator ≥ denominator`, no correction
step, and a tie of `discarded` and `halfway` broken by a nonzero remainder.

This argument is proved: the facts are `expo_bounds_of_sub`, `slt_expo_of_sub`,
`slt_sext_expo_of_sub` and `no_tie_of_sub` (with `mod4_of_exact`) in
`Builtins/Float/Divdf3/Tight.lean`, and the layer-1 variants
(`Builtins/Float/Divdf3/Annot.lean`, by `SubA`/`SubB`) turn them into the bound 197 of
`divdf3_impl`.

`faults` shows that the input `a = 0x0000000780a645d3`, `b = 0x0000000012b3f6ba` (both
subnormal), given 196 CUs, runs out of them before it returns: the kernel runs the model
on it (`runDepth_eq_runDepthV`, `decide +kernel`). So `divdf3_not_cu196` (in
`Builtins/Float/Divdf3.lean`) refutes every bound below 197 (`Satisfies.refute_fault`):
the bound is exact.
-/

open Sbpf

namespace Builtins.Float.Divdf3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "divdf3").getD 0) cu
    0x0000000780a645d3#64 0x0000000012b3f6ba#64 0 0

/-- With 196 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 196)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

end Builtins.Float.Divdf3.Worst
