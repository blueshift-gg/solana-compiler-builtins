import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Correct

/-!
# `__subdf3`: entry and spec

The entry slot and the spec of `__subdf3`, in a module of their own (the proof is
`Builtins/Float/Subdf3.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__subdf3` in the harness program (`Generated/Entries.lean`). -/
def subdf3Entry : Nat := (Generated.entry "subdf3").getD 0

example : (Generated.entry "subdf3").isSome = true := by decide

/-- The spec of `__subdf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def subdf3Spec : Spec where
  -- The headroom for the nested call of `__adddf3`, and `FrameOk` (`Builtins/Correct.lean`):
  -- what any build may assume about its frame.
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧
    FrameOk s
  post s s' := AgreesNaN (sub (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The most expensive feasible path: `lddw`, `xor64`, `call` and `exit` (4 CUs) plus
  -- the nested `__adddf3` (237, its tight bound; the longest syntactic path is 255).
  -- Proved tight by `subdf3_not_cu240`, witnessed in `Subdf3/Worst.lean`.
  cuBound _ := 241

end Builtins.Float
