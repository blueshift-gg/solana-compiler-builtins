import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Int128Conv
import Builtins.Correct

/-!
# `__fixdfti`: entry and spec

The entry slot and the spec of `__fixdfti`, in a module of their own (the proof is
`Builtins/Float/Fixdfti.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__fixdfti` in the harness program (`Generated/Entries.lean`). -/
def fixdftiEntry : Nat := (Generated.entry "fixdfti").getD 0

example : (Generated.entry "fixdfti").isSome = true := by decide

/-- The spec of `__fixdfti` (f64 → i128, `x as i128`): the f64 input in `r1` (any bits), the
i128 result in `r2:r0` (high half in `r2`, low half in `r0`, as `__divti3` returns its
quotient): Rust's saturating `as i128` (`Binary64.toInt128Sat`): truncation toward zero, NaN
to 0, magnitudes `≥ 2^127` (and `±∞`) to `i128::MAX` or `i128::MIN` by the sign. Rust's own
`as` guards the call with `__gedf2`/`__gtdf2`/`__unorddf2` and discards an out-of-range
result, but the spec pins the saturation (`to_int_unchecked` calls the symbol unguarded). -/
def fixdftiSpec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`): what any build may assume about its frame, e.g.
  -- to spill a register. The harness build does not touch the stack.
  pre := FrameOk
  post s s' := s'.regs 2 ++ s'.regs 0 = Binary64.toInt128Sat (s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward): the
  -- two-word path (`2^64 ≤ |x| < 2^127`); every input on it costs the same. `lake exe
  -- spec-check` checks the bytecode against it.
  cuBound _ := 26

end Builtins.Float
