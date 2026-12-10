import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Correct

/-!
# `__fixunsdfdi`: entry and spec

The entry slot and the spec of `__fixunsdfdi`, in a module of their own (the proof is
`Builtins/Float/Fixunsdfdi.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__fixunsdfdi` in the harness program (`Generated/Entries.lean`). -/
def fixunsdfdiEntry : Nat := (Generated.entry "fixunsdfdi").getD 0

example : (Generated.entry "fixunsdfdi").isSome = true := by decide

/-- The spec of `__fixunsdfdi`: inputs in `r1` (any bits), result in `r0`. -/
def fixunsdfdiSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = toNat64Sat (s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 15

end Builtins.Float
