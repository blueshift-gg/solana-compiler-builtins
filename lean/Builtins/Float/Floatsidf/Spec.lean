import Sbpf.Triple
import Ieee754.Binary64.IntConv
import Builtins.Correct

/-!
# `__floatsidf`: spec

The spec of `__floatsidf`, in a module of its own (the proof is
`Builtins/Float/Floatsidf/General.lean`, the entry slot `Builtins/Float/Floatsidf.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The spec of `__floatsidf`: the i32 in the low half of `r1`, the result's bits in `r0`.
The upper half of `r1` is not read: callers do not agree on it. Codegen's libcall
sign-extends the argument (`r1 <<= 32; r1 s>>= 32` before `call __floatsidf`, in
`libcall-probe`), but a Rust call through an `extern "C" fn(i32)` does not: the harness
loads it with `w1 = *(u32 *)(r10 - 0x14)`, zero-extending a negative `i32`. -/
def floatsidfSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = ofInt32 ((s.regs 1).setWidth 32)
  writes _ _ := False
  -- The longest feasible path through the body, which is loop-free (every jump is
  -- forward), counting 1 CU per executed instruction (`lddw` is one). `lake exe
  -- spec-check` checks the bytecode against it.
  cuBound _ := 29

end Builtins.Float
