import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry

/-!
# `__divdf3`: f64 division (spec; proof pending)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`
(`ldxdw r1, [r10 - 0x20]; ldxdw r2, [r10 - 0x18]` right before the `call` at slot
115), and the result comes back in `r0` (stored with `stxdw [r10 - 0x10], r0` right
after the call).

Contract: `r0` is `a / b` rounded to nearest, ties to even (`Binary64.div`), bit for bit
including the sign of zero and of infinity (`x / ±0`); where the IEEE result is NaN, any
NaN.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

`divdf3_verified` is **pending** (`sorry` in its `sat` field). It is not in `proved.txt`, and no module
listed there may import this file.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__divdf3` in the harness program (`Generated/Entries.lean`). -/
def divdf3Entry : Nat := (Generated.entry "divdf3").getD 0

example : (Generated.entry "divdf3").isSome = true := by decide

/-- The spec of `__divdf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def divdf3Spec : Spec where
  pre _ := True
  post s s' := AgreesNaN (div (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 208

/-- `divdf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem divdf3Spec_feasible : divdf3Spec.Feasible Generated.program divdf3Entry :=
  feasible_of_entryState (cu := 1000) trivial (by decide)

/-- `__divdf3` meets `divdf3Spec`. **Pending**: only `sat` is open; feasibility and CU
independence are proved. -/
theorem divdf3_verified : Verified Generated.program divdf3Entry divdf3Spec where
  sat := sorry  -- TODO(prover)
  feasible := divdf3Spec_feasible
  cuIndep := fun _ _ => rfl

end Builtins.Float
