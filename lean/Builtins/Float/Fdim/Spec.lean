import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.MinMax
import Builtins.Correct

/-!
# `fdim`: entry and spec

The entry slot and the spec of `fdim`, in a module of their own (the proof is
`Builtins/Float/Fdim.lean`), so that `lake exe spec-check` can test the spec against the bytecode
without building any proof.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `fdim` in the harness program (`Generated/Entries.lean`). -/
def fdimEntry : Nat := (Generated.entry "fdim").getD 0

example : (Generated.entry "fdim").isSome = true := by decide

/-- The spec of `fdim`: inputs in `r1`, `r2` (any bits), result in `r0`: `a - b` rounded to
nearest, ties to even, if `a > b`, `+0` if `a ≤ b` (`Binary64.fdim`,
`Ieee754/Binary64/MinMax.lean`), bit for bit; a quiet NaN if either operand is NaN. (The
model's `fdim` is NaN only then; the first clause alone admits any NaN where it is.) -/
def fdimSpec : Spec where
  -- The headroom for the nested call of `__adddf3`, and `FrameOk` (`Builtins/Correct.lean`):
  -- what any build may assume about its frame.
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64 ∧
    FrameOk s
  post s s' := AgreesNaN (fdim (s.regs 1) (s.regs 2)) (s'.regs 0) ∧
    ((isNaN (s.regs 1) || isNaN (s.regs 2)) = true → isQuietNaN (s'.regs 0) = true)
  writes _ _ := False
  -- The most expensive feasible path: 15 instructions of `fdim` (the NaN tests, the
  -- comparisons, `lddw`, `xor64`, `call`, `exit`) and `__adddf3`'s 236 on the path where
  -- `a` is nonnegative, or 17 and `__adddf3`'s 234 with its operands swapped on the path
  -- where both are negative (`Adddf3/Swap.lean`). The longest syntactic path is 267.
  -- Proved tight by `fdim_not_cu250`, witnessed in `Fdim/Worst.lean`.
  cuBound _ := 251

end Builtins.Float
