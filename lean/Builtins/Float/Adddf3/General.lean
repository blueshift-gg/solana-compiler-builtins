import Sbpf.Triple
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Adddf3.Layer1
import Builtins.Float.Adddf3.Math
import Builtins.Float.Adddf3.Worst
import Builtins.Witness
import Builtins.Float.Adddf3.Spec
import Builtins.Correct

/-!
# `__adddf3`: f64 addition (proved, for any program that holds its code)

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

1. `Adddf3.adddf3_impl_at` (`Builtins/Float/Adddf3/Layer1.lean`, with the annotation in
   `Adddf3/Annot.lean` and the obligations in `Adddf3/{Special,Normalize,Sum}.lean`): the
   bytecode returns `adddf3Impl (r1) (r2)`, the transcription of `src/float/adddf3.rs` in
   `Adddf3/Impl.lean`, within 236 CUs. The variants are cost functions of the
   transcription's stages (`Adddf3/Cost.lean`), bounded on finite nonzero operands by
   `Adddf3.finiteCost_le` (`Adddf3/CostBound.lean`).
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

`adddf3_verified_at` combines them with `Satisfies.mono`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.adddf3`): the proofs run on the code alone (`Code.adddf3.prog`, from slot
0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Adddf3.lean`
states them for the harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `adddf3_not_wrong_post` refutes the
post with the result plus one (on `1.0 + 2.0`, result `0x4008000000000000`).
The bound 236 is **tight**: it is the most expensive feasible path, 14 CUs below the
longest syntactic path (250), which falls through the special-case block back into the
finite path and rounds an exact tie after normalizing two subnormal operands, neither of
which an input reaches (`Builtins/Float/Adddf3/Worst.lean`; proved by the layer-1
annotation, see `Adddf3/CostBound.lean`). `Adddf3.Worst.faults_at` runs
`a = 0x0008000000000001`, `b = 0x8004000000000000` (both subnormal) in the kernel: given
235 CUs it runs out, so `adddf3_not_cu235` refutes every bound below 236.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- `adddf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem adddf3Spec_feasible (p : Program) (e : Nat) : adddf3Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `__adddf3`, the same for every build: `adddf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def adddf3Sem : SemSpec := adddf3Spec.sem

/-- `__adddf3` meets `adddf3Spec`. -/
theorem adddf3_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.adddf3) :
    Verified p e (adddf3Sem.withBound adddf3Spec.cuBound) :=
  show Verified p e adddf3Spec from {
  sat := (Adddf3.adddf3_impl_at p e h).mono (fun _ _ => trivial)
    (fun s s' _ h => by
      show AgreesNaN (add (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = Adddf3.adddf3Impl (s.regs 1) (s.regs 2) from h]
      exact Adddf3.adddf3Impl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := adddf3Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__adddf3` must meet `adddf3Sem`: this one does (within the harness bound). -/
theorem adddf3_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.adddf3) :
    Correct p e adddf3Sem :=
  (adddf3_verified_at p e h).correct

/-! ## No vacuity -/

/-- `1.0 + 2.0` (`0x3ff0000000000000 + 0x4000000000000000 = 0x4008000000000000`), at slot
`e`. -/
def adddf3WitnessAt (e : Nat) : State :=
  argState e 236 0x3ff0000000000000#64 0x4000000000000000#64 0 0

/-- The result plus one. -/
def adddf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = add (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on `1.0 + 2.0` (the result is not a NaN). -/
theorem adddf3_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.adddf3) :
    ¬ Correct p e { adddf3Sem with post := adddf3PostPlusOne } :=
  have hp : adddf3Spec.pre (adddf3WitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := adddf3Spec) (adddf3_verified_at p e h).sat
    (adddf3_verified_at p e h).cuIndep (adddf3WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [adddf3Spec] at h
      have hv : add 0x3ff0000000000000#64 0x4000000000000000#64 = 0x4008000000000000#64 := by
        decide
      have h1 : AgreesNaN (add 0x3ff0000000000000#64 0x4000000000000000#64) (s'.regs 0) := h
      have h2 : s'.regs 0 = add 0x3ff0000000000000#64 0x4000000000000000#64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 236 holds: the worst feasible input runs out of 235 CUs, so the
spec's bound is tight. -/
theorem adddf3_not_cu235_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.adddf3) :
    ¬ Satisfies p e { adddf3Spec with cuBound := fun _ => 235 } :=
  Satisfies.refute_fault (Adddf3.Worst.witnessAt e 235)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl (argState_frames _ _ _ _ _ _)
    (Nat.le_refl _) (Adddf3.Worst.faults_at p e h)

end Builtins.Float
