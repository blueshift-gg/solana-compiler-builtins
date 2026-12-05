import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Adddf3.Layer1
import Builtins.Float.Adddf3.Math
import Builtins.Float.Adddf3.Worst
import Builtins.NoVacuity

/-!
# `__adddf3`: f64 addition (proved)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`
(`ldxdw r1, [r10 - 0x20]; ldxdw r2, [r10 - 0x18]` right before the `call` at slot
42), and the result comes back in `r0` (stored with `stxdw [r10 - 0x10], r0` right
after the call).

Contract: `r0` is `a + b` rounded to nearest, ties to even (`Binary64.add`), bit for bit
including the sign of zero; where the IEEE result is NaN, any NaN.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

Proof, in two layers:

1. `Adddf3.adddf3_impl` (`Builtins/Float/Adddf3/Layer1.lean`, with the annotation in
   `Adddf3/Annot.lean` and the obligations in `Adddf3/{Special,Normalize,Sum}.lean`): the
   bytecode returns `adddf3Impl (r1) (r2)`, the transcription of `src/float/adddf3.rs` in
   `Adddf3/Impl.lean`, within 251 CUs.
2. `Adddf3.adddf3Impl_agrees` (`Adddf3/Math.lean`): `AgreesNaN (add a b) (adddf3Impl a b)`
   for all `a`, `b`, a pure statement about the reference model. The special operands
   are bit-pattern facts (`Adddf3/Math.lean`). On finite nonzero operands
   (`Adddf3/Finite.lean`) the operands are normalized (`Adddf3/Norm.lean`: significands
   `M ∈ [2^52, 2^53)`, the larger magnitude first, both multiples of `2^-1074`); the
   right shifts with a sticky bit (alignment, carry, subnormal result) are `jam`, which
   composes and commutes with the sum and the difference (`Adddf3/Jam.lean`), so the
   aligned sum or difference is `jam` of the exact one (`Adddf3/Core.lean`), and
   rounding only sees `jam` of the exact value (`roundExact_jam`, from
   `Divdf3/RoundExtra.lean`'s `roundExact_congr_low`); the rounding and packing, normal
   and subnormal, is `Adddf3/Pack.lean`. An exact cancellation gives `+0`, as in the
   model.

`adddf3_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Builtins/NoVacuity.lean`): `adddf3_not_wrong_post` refutes the
post with the result plus one (on `1.0 + 2.0`, result `0x4008000000000000`).
The bound 251 is the longest syntactic path and is **not tight**: it falls through the
special-case block back into the finite path, and rounds an exact tie after normalizing
two subnormal operands, neither of which an input reaches
(`Builtins/Float/Adddf3/Worst.lean` explains why). The most expensive feasible path is
237 CUs: `Adddf3.Worst.cu` proves that `a = 0x0008000000000001`,
`b = 0x8004000000000000` (both subnormal) takes exactly 237 CUs, so `adddf3_not_cu236`
refutes every bound below 237. The bound over-approximates by 14 CUs.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The entry slot of `__adddf3` in the harness program (`Generated/Entries.lean`). -/
def adddf3Entry : Nat := (Generated.entry "adddf3").getD 0

example : (Generated.entry "adddf3").isSome = true := by decide

/-- The spec of `__adddf3`: inputs in `r1`, `r2` (any bits), result in `r0`. -/
def adddf3Spec : Spec where
  pre _ := True
  post s s' := AgreesNaN (add (s.regs 1) (s.regs 2)) (s'.regs 0)
  writes _ _ := False
  -- The longest path through the body, which is loop-free (every jump is forward),
  -- counting 1 CU per executed instruction (`lddw` is one). `lake exe spec-check`
  -- recomputes this from the bytecode and fails if it differs, and also runs the
  -- bytecode against the bound.
  cuBound _ := 251

/-- `adddf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem adddf3Spec_feasible : adddf3Spec.Feasible Generated.program adddf3Entry :=
  feasible_of_entryState (cu := 1000) trivial (by decide)

/-- `__adddf3` meets `adddf3Spec`. -/
theorem adddf3_verified : Verified Generated.program adddf3Entry adddf3Spec where
  sat := Adddf3.adddf3_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesNaN (add (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = Adddf3.adddf3Impl (s.regs 1) (s.regs 2) from h]
      exact Adddf3.adddf3Impl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := adddf3Spec_feasible
  cuIndep := fun _ _ => rfl

/-! ## No vacuity -/

/-- `1.0 + 2.0` (`0x3ff0000000000000 + 0x4000000000000000 = 0x4008000000000000`). -/
def adddf3Witness : State :=
  argState adddf3Entry 251 0x3ff0000000000000#64 0x4000000000000000#64 0 0

/-- The result plus one. -/
def adddf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = add (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on `1.0 + 2.0` (the result is not a NaN). -/
theorem adddf3_not_wrong_post :
    ¬ Satisfies Generated.program adddf3Entry { adddf3Spec with post := adddf3PostPlusOne } :=
  adddf3_verified.sat.refute_post adddf3Witness trivial rfl (argState_frames _ _ _ _ _ _)
    (by decide) fun s' h h' => by
      have hv : add 0x3ff0000000000000#64 0x4000000000000000#64 = 0x4008000000000000#64 := by
        decide
      have h1 : AgreesNaN (add 0x3ff0000000000000#64 0x4000000000000000#64) (s'.regs 0) := h
      have h2 : s'.regs 0 = add 0x3ff0000000000000#64 0x4000000000000000#64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 237 holds: the worst feasible input takes exactly 237 CUs (the
spec's 251 is not tight, see the module doc). -/
theorem adddf3_not_cu236 :
    ¬ Satisfies Generated.program adddf3Entry { adddf3Spec with cuBound := fun _ => 236 } :=
  Adddf3.Worst.cu.refute_cu Adddf3.Worst.witness trivial Adddf3.Worst.witness_pre rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
