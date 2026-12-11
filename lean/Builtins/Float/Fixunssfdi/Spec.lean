import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.IntConv
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__fixunssfdi`: entry and spec

The entry slot and the spec of `__fixunssfdi`, in a module of their own (the proof is
`Builtins/Float/Fixunssfdi.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__fixunssfdi` in the harness program (`Generated/Entries.lean`). -/
def fixunssfdiEntry : Nat := (Generated.entry "fixunssfdi").getD 0

example : (Generated.entry "fixunssfdi").isSome = true := by decide

/-- The spec of `__fixunssfdi` (f32 → u64, `x as u64`): the f32 input in the low half of
`r1` (`f32Arg`; the high half may hold anything), the u64 result in `r0`: Rust's saturating
`as u64` (`Binary32.toNat64Sat`): truncation toward zero, NaN and negative values (`-0.5`,
`-∞`) to 0, values `≥ 2^64` and `+∞` to `u64::MAX`. Rust's own `as` guards the call with
`__gesf2`/`__gtsf2` and ignores the result out of range, but the spec pins it, as
`__fixunsdfdi`'s does. -/
def fixunssfdiSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 0 = Binary32.toNat64Sat (f32Arg (s.regs 1))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward):
  -- The conversion path (`1 ≤ x < 2^64`), the longest; every input on it costs the same. `lake exe spec-check`
  -- checks the bytecode against it.
  cuBound _ := 15

end Builtins.Float
