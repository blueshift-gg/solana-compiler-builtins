import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry

/-!
# `__gtdf2`: f64 comparison, `a > b` (spec; proof pending)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`
(`ldxdw r2, [r10 - 0x18]; ldxdw r1, [r10 - 0x20]` right before the `callx r9` at slot
401), and the result comes back in `r0` (stored with `stxdw [r10 - 0x10], r0` right
after the call).

Contract: the libgcc predicate contract: `r0`, read as a signed 64-bit integer, is
`> 0` exactly when `a > b` (`Binary64.gt`), which is false when either operand is NaN
(`+0 > -0` does not hold). Also, `r0` is `-1`, `0` or
`1` as a 64-bit value (sign-extended), so a caller that reads only the low 32 bits as
an `i32`, as LLVM types the comparison libcalls, gets the same answer. Which of the
three is returned is pinned only through the predicate.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

`gtdf2_verified` is **pending** (`sorry` in its `sat` field). It is not in `proved.txt`, and no module
listed there may import this file.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__gtdf2` in the harness program (`Generated/Entries.lean`). -/
def gtdf2Entry : Nat := (Generated.entry "gtdf2").getD 0

example : (Generated.entry "gtdf2").isSome = true := by decide

/-- The spec of `__gtdf2`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def gtdf2Spec : Spec where
  pre _ := True
  post s s' := (s'.regs 0 = -1 ∨ s'.regs 0 = 0 ∨ s'.regs 0 = 1) ∧
    (0 < (s'.regs 0).toInt ↔ gt (s.regs 1) (s.regs 2) = true)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 22

/-- `gtdf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem gtdf2Spec_feasible : gtdf2Spec.Feasible Generated.program gtdf2Entry :=
  feasible_of_entryState (cu := 1000) trivial (by decide)

/-- `__gtdf2` meets `gtdf2Spec`. **Pending**: only `sat` is open; feasibility and CU
independence are proved. -/
theorem gtdf2_verified : Verified Generated.program gtdf2Entry gtdf2Spec where
  sat := sorry  -- TODO(prover)
  feasible := gtdf2Spec_feasible
  cuIndep := fun _ _ => rfl

end Builtins.Float
