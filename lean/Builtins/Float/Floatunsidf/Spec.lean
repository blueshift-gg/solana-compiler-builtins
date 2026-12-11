import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.IntConv
import Builtins.Correct

/-!
# `__floatunsidf`: entry and spec

The entry slot and the spec of `__floatunsidf`, in a module of their own (the proof is
`Builtins/Float/Floatunsidf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatunsidf` in the harness program (`Generated/Entries.lean`). -/
def floatunsidfEntry : Nat := (Generated.entry "floatunsidf").getD 0

example : (Generated.entry "floatunsidf").isSome = true := by decide

/-- The spec of `__floatunsidf`: the u32 in the low half of `r1`, the result's bits in `r0`.
The upper half of `r1` is not read: no caller promises it (see `floatsidfSpec`; LLVM
compiles the callee to zero-extend it first, `r1 <<= 32; r1 >>= 32`). -/
def floatunsidfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = ofNat32 ((s.regs 1).setWidth 32)
  writes _ _ := False
  -- The longest feasible path through the body, which is loop-free (every jump is
  -- forward), counting 1 CU per executed instruction (`lddw` is one). `lake exe
  -- spec-check` checks the bytecode against it.
  cuBound _ := 25

end Builtins.Float
