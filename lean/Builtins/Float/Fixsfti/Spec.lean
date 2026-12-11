import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.Int128Conv
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__fixsfti`: entry and spec

The entry slot and the spec of `__fixsfti`, in a module of their own (the proof is
`Builtins/Float/Fixsfti.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__fixsfti` in the harness program (`Generated/Entries.lean`). -/
def fixsftiEntry : Nat := (Generated.entry "fixsfti").getD 0

example : (Generated.entry "fixsfti").isSome = true := by decide

/-- The spec of `__fixsfti` (f32 → i128, `x as i128`): the f32 input in the low half of `r1`
(`f32Arg`; the high half may hold anything), the i128 result in `r2:r0` (high half in `r2`,
low half in `r0`, as `__divti3` returns its quotient): Rust's saturating `as i128`
(`Binary32.toInt128Sat`): truncation toward zero, NaN to 0, magnitudes `≥ 2^127` (and `±∞`)
to `i128::MAX` or `i128::MIN` by the sign. Rust's own `as` guards the call with
`__gesf2`/`__gtsf2`/`__unordsf2` and discards an out-of-range result, but the spec pins the
saturation (`to_int_unchecked` calls the symbol unguarded). -/
def fixsftiSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 2 ++ s'.regs 0 = Binary32.toInt128Sat (f32Arg (s.regs 1))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (its one backward jump is a
  -- `goto` to the `exit`): the two-word path (`2^64 ≤ |x| < 2^127`); every input on it
  -- costs the same. `lake exe spec-check` checks the bytecode against it.
  cuBound _ := 29

end Builtins.Float
