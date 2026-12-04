import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry

/-!
# `__subdf3`: f64 subtraction (spec; proof pending)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`
(`ldxdw r1, [r10 - 0x20]; ldxdw r2, [r10 - 0x18]` right before the `call` at slot
2820), and the result comes back in `r0` (stored with `stxdw [r10 - 0x10], r0` right
after the call).

Contract: `r0` is `a - b` rounded to nearest, ties to even (`Binary64.sub`, i.e.
`a + (-b)`), bit for bit including the sign of zero; where the IEEE result is NaN, any
NaN.

`__subdf3` flips the sign of `r2` and makes a nested `call` to `__adddf3` (it is
`lddw r3, 0x8000000000000000; xor64 r2, r3; call __adddf3; exit`). So it writes no
memory of its own, but its `pre` gives what the nested call needs (`Sbpf/Triple.lean`,
"Composition"): one more frame below the depth limit, and an `r10` that does not wrap
when the frame is pushed.

`subdf3_verified` is **pending** (`sorry` in its `sat` field). It is not in `proved.txt`, and no module
listed there may import this file.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__subdf3` in the harness program (`Generated/Entries.lean`). -/
def subdf3Entry : Nat := (Generated.entry "subdf3").getD 0

example : (Generated.entry "subdf3").isSome = true := by decide

/-- The spec of `__subdf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def subdf3Spec : Spec where
  pre s := s.frames.length + 1 < maxCallDepth ∧ (s.regs 10).toNat + stackFrameSize < 2 ^ 64
  post s s' := AgreesNaN (sub (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The longest path: `lddw`, `xor64`, `call` and `exit` (4 CUs) plus the nested
  -- `__adddf3` (251). The body is loop-free; `lake exe spec-check` recomputes this
  -- from the bytecode and fails if it differs.
  cuBound _ := 255

/-- `subdf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem subdf3Spec_feasible : subdf3Spec.Feasible Generated.program subdf3Entry :=
  feasible_of_entryState (cu := 1000) ⟨by decide, by decide⟩ (by decide)

/-- `__subdf3` meets `subdf3Spec`. **Pending**: only `sat` is open; feasibility and CU
independence are proved. -/
theorem subdf3_verified : Verified Generated.program subdf3Entry subdf3Spec where
  sat := sorry  -- TODO(prover)
  feasible := subdf3Spec_feasible
  cuIndep := fun _ _ => rfl

end Builtins.Float
