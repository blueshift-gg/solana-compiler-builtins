import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.Cbrt
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `cbrtf`: entry and spec

The entry slot and the spec of `cbrtf`, in a module of their own (the proof is
`Builtins/Float/Cbrtf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `cbrtf` in the harness program (`Generated/Entries.lean`). -/
def cbrtfEntry : Nat := (Generated.entry "cbrtf").getD 0

-- The extraction found the entry (otherwise `cbrtfEntry` would be the `getD` default).
#guard (Generated.entry "cbrtf").isSome

/-- The spec of `cbrtf`: the `f32` in the low half of `r1` (`f32Arg`; the high half may
hold anything), the result in `r0`, zero-extended: the cube root, correctly rounded
(nearest, ties to even; `Ieee754/Binary32/Cbrt.lean`), bit for bit (`cbrt(-x) = -cbrt(x)`,
`±0` and `±∞` unchanged), or any quiet NaN where it is NaN (`Binary32.AgreesQNaN`). -/
def cbrtfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesQNaN (Binary32.cbrt (f32Arg (s.regs 1))) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The worst path, 1 CU per executed instruction (`lddw` is one): a subnormal operand
  -- of 1 or 2 significant bits (all three steps of the normalization). Every path through
  -- the bytecode is feasible, so this is also the longest syntactic path. Proved tight by
  -- `cbrtf_not_cu74`.
  cuBound _ := 75

end Builtins.Float
