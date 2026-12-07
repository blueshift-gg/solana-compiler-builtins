import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Udivmod128

/-!
# `__divti3`: i128 division (spec; proof pending)

ABI, as `__udivti3`: `n = r2:r1`, `d = r4:r3`, the quotient comes back in `r2:r0`.

Contract: the quotient truncated toward zero, `BitVec.sdiv` on 128 bits. That also
fixes the two cases Rust's `/` never passes on: `d = 0` gives 0, and
`i128::MIN / -1` wraps to `i128::MIN`.

The body is `udivmod128` on the absolute values, inlined as in `__udivti3`, with the
sign applied to the quotient. It spills to its stack frame like `__udivti3`, so the
precondition is the same `DivPre`.

The CU bound is `__udivti3`'s proved bound, 283, plus the 51 slots this body has more
than `__udivti3`'s (606 against 555), each counted once. That holds if the inlined
division has the paths of `__udivti3` and the sign handling has no loop. It is not
checked against the bytecode yet: `spec-check` rejects loops, so it cannot recompute
the bound as it does for the float specs. `make cu-bounds` checks it on every scenario.

`divti3_verified` is **pending** (`sorry` in its `sat` field). It is not in `proved.txt`, and no module
listed there may import this file.
-/

namespace Builtins

open Sbpf Builtins.Udivmod128

/-- The entry slot of `__divti3` in the harness program (`Generated/Entries.lean`). -/
def divti3Entry : Nat := (Generated.entry "divti3").getD 0

#guard (Generated.entry "divti3").isSome

/-- The spec of `__divti3`: `n = r2:r1`, `d = r4:r3`, quotient `r2:r0 = n.sdiv d` as
`BitVec 128`; the stack scratch only; at most 334 CUs. -/
def divti3Spec : Spec where
  pre := DivPre
  post s s' := s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1).sdiv (s.regs 4 ++ s.regs 3)
  writes _ _ := False
  cuBound _ := 334

/-- `divti3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem divti3Spec_feasible : divti3Spec.Feasible Generated.program divti3Entry :=
  Float.feasible_of_entryState (cu := 334) ⟨⟨48, rfl⟩, by decide, by decide⟩ (Nat.le_refl _)

/-- `__divti3` meets `divti3Spec`. **Pending**: only `sat` is open; feasibility and CU
independence are proved. -/
theorem divti3_verified : Verified Generated.program divti3Entry divti3Spec where
  sat := sorry  -- TODO(prover)
  feasible := divti3Spec_feasible
  cuIndep := fun _ _ => rfl

end Builtins
