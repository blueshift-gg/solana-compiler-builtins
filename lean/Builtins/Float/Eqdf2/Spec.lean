import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.CmpSpec
import Builtins.Correct

/-!
# `__eqdf2`: entry and spec

The entry slot and the spec of `__eqdf2`, in a module of their own (the proof is
`Builtins/Float/Eqdf2.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__eqdf2` in the harness program (`Generated/Entries.lean`). -/
def eqdf2Entry : Nat := (Generated.entry "eqdf2").getD 0

example : (Generated.entry "eqdf2").isSome = true := by decide

/-- The spec of `__eqdf2`: inputs in `r1`, `r2` (any bits), result in `r0`. The result is
compiler-builtins' value (`leResult`); the caller tests `= 0` (`a = b`, `Binary64.eq`), on
the whole register or its low 32 bits. -/
def eqdf2Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = leResult (s.regs 1) (s.regs 2) ∧
    (s'.regs 0 = 0 ↔ eq (s.regs 1) (s.regs 2) = true) ∧
    (lo32 (s'.regs 0) = 0 ↔ eq (s.regs 1) (s.regs 2) = true)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 22

end Builtins.Float
