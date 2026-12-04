import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry

/-!
# `__floatundidf`: u64 to f64 (spec; proof pending)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the integer is passed
in `r1` (`ldxdw r1, [r10 - 0x18]` right before the `callx r9`
at slot 242), and the result's bit pattern comes back in `r0` (stored with
`stxdw [r10 - 0x10], r0` right after the call).

Contract: `r0` is the bit pattern of the unsigned 64-bit integer `r1` rounded to the
nearest f64, ties to even (`Binary64.ofNat64`; never NaN, `0 ↦ +0`).

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

`floatundidf_verified` is **pending** (`sorry` in its `sat` field). It is not in `proved.txt`, and no module
listed there may import this file.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__floatundidf` in the harness program (`Generated/Entries.lean`). -/
def floatundidfEntry : Nat := (Generated.entry "floatundidf").getD 0

example : (Generated.entry "floatundidf").isSome = true := by decide

/-- The spec of `__floatundidf`: inputs in `r1` (any bits), result in `r0`. -/
def floatundidfSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = ofNat64 (s.regs 1)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 58

/-- `floatundidfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem floatundidfSpec_feasible : floatundidfSpec.Feasible Generated.program floatundidfEntry :=
  feasible_of_entryState (cu := 1000) trivial (by decide)

/-- `__floatundidf` meets `floatundidfSpec`. **Pending**: only `sat` is open; feasibility and CU
independence are proved. -/
theorem floatundidf_verified : Verified Generated.program floatundidfEntry floatundidfSpec where
  sat := sorry  -- TODO(prover)
  feasible := floatundidfSpec_feasible
  cuIndep := fun _ _ => rfl

end Builtins.Float
