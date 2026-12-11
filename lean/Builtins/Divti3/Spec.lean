import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Correct

/-!
# `__divti3`: entry and spec

The entry slot and the spec of `__divti3`, in a module of their own (the proof is
`Builtins/Divti3.lean`), so that `lake exe spec-check` can test the spec against the
bytecode without building any proof.

**ABI** (the harness call site, as `__udivti3`'s): `a = r2:r1` (hi:lo), `b = r4:r3`, the
quotient in `r2:r0`.

**Semantics**: Rust's `i128 /`, division truncating toward zero (`Int.tdiv`), on every input:
the precondition excludes no operands. LLVM's `sdiv` leaves `b = 0` and `i128::MIN / -1`
undefined, and Rust checks both before it divides (`/` panics, `checked_div` and
`wrapping_div` branch); here they are defined anyway: `Int.tdiv a 0 = 0`, and
`i128::MIN / -1 = 2^127` wraps to `i128::MIN` (`BitVec.ofInt`). Every other quotient fits,
so the wrap changes nothing there (`divti3_toInt` in `Builtins/Divti3.lean`).
-/

namespace Builtins.Divti3

open Sbpf

/-- The entry slot of `__divti3` in the harness program (`Generated/Entries.lean`). -/
def entry : Nat := (Generated.entry "divti3").getD 0

/-- The dividend `r2:r1` as a 128-bit two's complement value. -/
def A (s : State) : BitVec 128 := s.regs 2 ++ s.regs 1

/-- The divisor `r4:r3` as a 128-bit two's complement value. -/
def B (s : State) : BitVec 128 := s.regs 4 ++ s.regs 3

/-- The spec of `__divti3`: `r2:r0` is `a / b` truncated toward zero, as `i128`. -/
def spec : Spec where
  -- `FrameOk` (`Builtins/Correct.lean`), and what the nested call of `__udivti3` needs: one
  -- more frame below the depth limit, and room in the stack region for it (every call entry
  -- with a free call level has both, `pre_of_callEntry`).
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize ≤ stackEnd ∧
    FrameOk s
  post s s' := s'.regs 2 ++ s'.regs 0 = BitVec.ofInt 128 ((A s).toInt.tdiv (B s).toInt)
  writes _ _ := False
  -- Tight (`divti3_not_cu258`): the wrapper's costliest path with a nonzero quotient (18)
  -- plus `__udivti3`'s 241 on `i128` magnitudes, or its costliest path (19, a quotient with a
  -- zero low half) plus 240 (`Builtins/Divti3.lean`).
  cuBound _ := 259

end Builtins.Divti3
