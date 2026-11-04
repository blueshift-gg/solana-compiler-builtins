import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Udivmod128

/-!
# `__modti3`: i128 remainder (spec; proof pending)

ABI, as `__umodti3`: `n = r2:r1`, `d = r4:r3`, the remainder comes back in `r2:r0`.

Contract: the remainder of the division truncated toward zero, `BitVec.srem` on 128
bits, so it takes the dividend's sign. That also fixes the two cases Rust's `%` never
passes on: `d = 0` gives `n`, and `i128::MIN % -1` is 0.

The body is `udivmod128` on the absolute values, inlined as in `__umodti3`, with the
dividend's sign applied to the remainder. It spills to its stack frame like
`__umodti3`, so the precondition is the same `DivPre`.

The CU bound is `__umodti3`'s proved bound, 287, plus the 26 slots this body has more
than `__umodti3`'s (576 against 550), each counted once. That holds if the inlined
division has the paths of `__umodti3` and the sign handling has no loop. It is not
checked against the bytecode yet: `spec-check` rejects loops, so it cannot recompute
the bound as it does for the float specs. `make cu-bounds` checks it on every scenario.

`modti3_verified` is **pending** (`sorry` in its `sat` field). It is not in `proved.txt`, and no module
listed there may import this file.
-/

namespace Builtins

open Sbpf Builtins.Udivmod128

/-- The entry slot of `__modti3` in the harness program (`Generated/Entries.lean`). -/
def modti3Entry : Nat := (Generated.entry "modti3").getD 0

#guard (Generated.entry "modti3").isSome

/-- The spec of `__modti3`: `n = r2:r1`, `d = r4:r3`, remainder `r2:r0 = n.srem d` as
`BitVec 128`; the stack scratch only; at most 313 CUs. -/
def modti3Spec : Spec where
  pre := DivPre
  post s s' := s'.regs 2 ++ s'.regs 0 = (s.regs 2 ++ s.regs 1).srem (s.regs 4 ++ s.regs 3)
  writes _ _ := False
  cuBound _ := 313

/-- `modti3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem modti3Spec_feasible : modti3Spec.Feasible Generated.program modti3Entry :=
  Float.feasible_of_entryState (cu := 313) ⟨⟨48, rfl⟩, by decide, by decide⟩ (Nat.le_refl _)

/-- `__modti3` meets `modti3Spec`. **Pending**: only `sat` is open; feasibility and CU
independence are proved. -/
theorem modti3_verified : Verified Generated.program modti3Entry modti3Spec where
  sat := sorry  -- TODO(prover)
  feasible := modti3Spec_feasible
  cuIndep := fun _ _ => rfl

end Builtins
