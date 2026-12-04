import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry

/-!
# `__fixunsdfdi`: f64 to u64 (spec; proof pending)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` is passed as
its IEEE-754 bit pattern in `r1` (`ldxdw r1, [r10 - 0x18]` right before the `callx r9`
at slot 183), and the u64 result comes back in `r0` (stored with
`stxdw [r10 - 0x10], r0` right after the call).

Contract: `r0` is Rust's saturating `a as u64` (`Binary64.toNat64Sat`): truncation toward
zero, NaN and negative values (including `-∞` and `-0.5`) give 0, values `≥ 2^64` and
`+∞` give `u64::MAX`. This pins the saturating behaviour `program-test` checks; the
libgcc contract leaves out-of-range inputs undefined.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

`fixunsdfdi_verified` is **pending** (`sorry` in its `sat` field). It is not in `proved.txt`, and no module
listed there may import this file.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__fixunsdfdi` in the harness program (`Generated/Entries.lean`). -/
def fixunsdfdiEntry : Nat := (Generated.entry "fixunsdfdi").getD 0

example : (Generated.entry "fixunsdfdi").isSome = true := by decide

/-- The spec of `__fixunsdfdi`: inputs in `r1` (any bits), result in `r0`. -/
def fixunsdfdiSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = toNat64Sat (s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 15

/-- `fixunsdfdiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixunsdfdiSpec_feasible : fixunsdfdiSpec.Feasible Generated.program fixunsdfdiEntry :=
  feasible_of_entryState (cu := 1000) trivial (by decide)

/-- `__fixunsdfdi` meets `fixunsdfdiSpec`. **Pending**: only `sat` is open; feasibility and CU
independence are proved. -/
theorem fixunsdfdi_verified : Verified Generated.program fixunsdfdiEntry fixunsdfdiSpec where
  sat := sorry  -- TODO(prover)
  feasible := fixunsdfdiSpec_feasible
  cuIndep := fun _ _ => rfl

end Builtins.Float
