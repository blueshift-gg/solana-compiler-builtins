import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Cbrt
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `cbrt`: entry and spec

The entry slot and the spec of `cbrt`, in a module of their own (the proof is
`Builtins/Float/Cbrt.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `cbrt` in the harness program (`Generated/Entries.lean`). -/
def cbrtEntry : Nat := (Generated.entry "cbrt").getD 0

-- The extraction found the entry (otherwise `cbrtEntry` would be the `getD` default).
#guard (Generated.entry "cbrt").isSome

/-- The spec of `cbrt`: the operand's bits in `r1`, the result's in `r0`: the cube root,
correctly rounded (nearest, ties to even; `Ieee754/Binary64/Cbrt.lean`), bit for bit
(`cbrt(-x) = -cbrt(x)`, `±0` and `±∞` unchanged), or any quiet NaN where it is NaN
(`Binary64.AgreesQNaN`). -/
def cbrtSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := Binary64.AgreesQNaN (Binary64.cbrt (s.regs 1)) (s'.regs 0)
  writes _ _ := False
  -- The worst path, 1 CU per executed instruction (`lddw` is one): a subnormal operand
  -- whose normalization takes its last four steps. Every path through the bytecode that
  -- is not proved infeasible is feasible, and this one is the longest. Proved tight by
  -- `cbrt_not_cu141`.
  cuBound _ := 142

end Builtins.Float
