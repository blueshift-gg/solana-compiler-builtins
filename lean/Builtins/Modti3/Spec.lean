import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Correct

/-!
# `__modti3`: entry and spec

The entry slot and the spec of `__modti3`, in a module of their own (the proof is
`Builtins/Modti3.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.

**ABI** (the harness call site, as `__umodti3`'s): `a = r2:r1` (hi:lo), `b = r4:r3`, the
remainder in `r2:r0`.

**Semantics**: Rust's `i128 %`, the remainder of the division truncating toward zero
(`Int.tmod`: it takes the dividend's sign), exactly, on every input: the precondition excludes
no operands. LLVM's `srem` leaves `b = 0` and `i128::MIN % -1` undefined, and Rust checks both
before it divides (`%` panics, `checked_rem` and `wrapping_rem` branch); here they are defined
anyway: `Int.tmod a 0 = a`, and `i128::MIN % -1 = 0`. The remainder always fits in `i128`, so
the post is an equation on `Int`, with no wrap.
-/

namespace Builtins.Modti3

open Sbpf

/-- The entry slot of `__modti3` in the harness program (`Generated/Entries.lean`). -/
def entry : Nat := (Generated.entry "modti3").getD 0

/-- The dividend `r2:r1` as a 128-bit two's complement value. -/
def A (s : State) : BitVec 128 := s.regs 2 ++ s.regs 1

/-- The divisor `r4:r3` as a 128-bit two's complement value. -/
def B (s : State) : BitVec 128 := s.regs 4 ++ s.regs 3

/-- The spec of `__modti3`: `r2:r0`, read as `i128`, is `a % b` with the dividend's sign. -/
def spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`), and what the nested call of `__umodti3` needs: one
  -- more frame below the depth limit, and room in the stack region for it (every call entry
  -- with a free call level has both, `pre_of_callEntry`).
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize ≤ stackEnd ∧
    FrameOk s
  post s s' := (s'.regs 2 ++ s'.regs 0).toInt = (A s).toInt.tmod (B s).toInt
  writes _ _ := False
  -- Tight (`modti3_not_cu270`): the wrapper's path, 20 plus one for each zero low word among
  -- the magnitudes and the remainder, plus `__umodti3`'s bound on `i128` magnitudes, 251 minus
  -- one for each of them (`Builtins/Modti3.lean`).
  cuBound _ := 271

end Builtins.Modti3
