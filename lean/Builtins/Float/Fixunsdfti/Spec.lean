import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Int128Conv
import Builtins.Correct

/-!
# `__fixunsdfti`: entry and spec

The entry slot and the spec of `__fixunsdfti`, in a module of their own (the proof is
`Builtins/Float/Fixunsdfti.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__fixunsdfti` in the harness program (`Generated/Entries.lean`). -/
def fixunsdftiEntry : Nat := (Generated.entry "fixunsdfti").getD 0

example : (Generated.entry "fixunsdfti").isSome = true := by decide

/-- The spec of `__fixunsdfti` (f64 → u128, `x as u128`): the f64 input in `r1` (any bits),
the u128 result in `r2:r0` (high half in `r2`, low half in `r0`, as `__udivti3` returns its
quotient): Rust's saturating `as u128` (`Binary64.toNat128Sat`): truncation toward zero, NaN
and negative values (including `-∞` and `-0.5`) to 0, values `≥ 2^128` and `+∞` to
`u128::MAX`. Rust's own `as` guards the call with `__gedf2`/`__gtdf2` and discards an
out-of-range result, but the spec pins the saturation (`to_int_unchecked` calls the symbol
unguarded). -/
def fixunsdftiSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 2 ++ s'.regs 0 = Binary64.toNat128Sat (s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward): the
  -- two-word path (`2^64 ≤ x < 2^128`) and the one-word path (`1 ≤ x < 2^64`) cost the
  -- same. `lake exe spec-check` checks the bytecode against it.
  cuBound _ := 18

end Builtins.Float
