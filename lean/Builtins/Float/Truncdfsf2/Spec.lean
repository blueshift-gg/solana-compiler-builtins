import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__truncdfsf2`: entry and spec

The entry slot and the spec of `__truncdfsf2`, in a module of their own (the proof is
`Builtins/Float/Truncdfsf2.lean`), so that `lake exe spec-check` can test the spec against
the bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__truncdfsf2` in the harness program (`Generated/Entries.lean`). -/
def truncdfsf2Entry : Nat := (Generated.entry "truncdfsf2").getD 0

example : (Generated.entry "truncdfsf2").isSome = true := by decide

/-- The spec of `__truncdfsf2` (f64 → f32, `x as f32`): the f64 input in `r1` (any bits),
the binary32 result in `r0`, zero-extended: LLVM's callers take an `f32` result as
zero-extended (they pass it on as an argument, or as `to_bits() as u64`, unmasked), so the
high half is part of the contract. The low half is the rounding to nearest, ties to even
(`Binary32.ofBinary64`: overflow to `±∞`, gradual underflow, signed zeros), any NaN for a
NaN (`Binary32.AgreesNaN`). -/
def truncdfsf2Spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := (s'.regs 0).toNat < 2 ^ 32 ∧
    Binary32.AgreesNaN (Binary32.ofBinary64 (s.regs 1)) (f32Arg (s'.regs 0))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward): a
  -- subnormal result. `lake exe spec-check` recomputes it from the bytecode and fails if
  -- it differs.
  cuBound _ := 33

end Builtins.Float
