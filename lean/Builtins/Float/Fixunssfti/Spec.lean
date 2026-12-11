import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.Int128Conv
import Builtins.Float.CmpSfSpec
import Builtins.Correct

/-!
# `__fixunssfti`: entry and spec

The entry slot and the spec of `__fixunssfti`, in a module of their own (the proof is
`Builtins/Float/Fixunssfti.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__fixunssfti` in the harness program (`Generated/Entries.lean`). -/
def fixunssftiEntry : Nat := (Generated.entry "fixunssfti").getD 0

example : (Generated.entry "fixunssfti").isSome = true := by decide

/-- The spec of `__fixunssfti` (f32 → u128, `x as u128`): the f32 input in the low half of
`r1` (`f32Arg`; the high half may hold anything), the u128 result in `r2:r0` (high half in
`r2`, low half in `r0`, as `__udivti3` returns its quotient): Rust's saturating `as u128`
(`Binary32.toNat128Sat`): truncation toward zero, NaN and negative values (including `-∞`
and `-0.5`) to 0, `+∞` to `u128::MAX` (every finite f32 is below `2^128`). Rust's own `as`
guards the call with `__gesf2`/`__gtsf2` and discards an out-of-range result, but the spec
pins the saturation (`to_int_unchecked` calls the symbol unguarded). -/
def fixunssftiSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 2 ++ s'.regs 0 = Binary32.toNat128Sat (f32Arg (s.regs 1))
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward): the
  -- two-word path (`2^64 ≤ x < ∞`); every input on it costs the same. `lake exe
  -- spec-check` checks the bytecode against it.
  cuBound _ := 24

end Builtins.Float
