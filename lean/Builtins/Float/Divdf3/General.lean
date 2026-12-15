import Sbpf.Triple
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Divdf3.Layer1
import Builtins.Float.Divdf3.Math
import Builtins.Float.Divdf3.Worst
import Builtins.Witness
import Builtins.Float.Divdf3.Spec
import Builtins.Correct

/-!
# `__divdf3`: f64 division (proved, for any program that holds its code)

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

Proof, in two layers:

1. `Divdf3.divdf3_impl_at` (`Builtins/Float/Divdf3/Layer1.lean`, with the annotation in
   `Divdf3/Annot.lean` and the obligations in `Divdf3/{Entry,Round}.lean`): the bytecode
   returns `divdf3Impl (r1) (r2)`, the transcription of `src/float/divdf3.rs` in
   `Divdf3/Impl.lean`, within 197 CUs (path-sensitive variants, with the feasibility
   facts of `Divdf3/Tight.lean`).
2. `Divdf3.divdf3Impl_agrees` (`Divdf3/Math.lean`): `AgreesNaN (div a b) (divdf3Impl a b)`
   for all `a`, `b`, a pure statement about the reference model. The special operands
   are bit-pattern facts (`Divdf3/Special.lean`); on finite nonzero operands the
   normalization (`Divdf3/Norm.lean`), the two-step long division with its one
   correction (`Divdf3/LongDiv.lean`: `Q = ⌊N·2^54/D⌋ ∈ [2^54, 2^55)` and the exact
   remainder), and the rounding and packing (`Divdf3/Pack.lean`, normal and subnormal
   results) give `roundExact (2Q + [R ≠ 0])`, which equals the model's
   110-extra-bit quotient plus sticky by `roundExact_sticky_refine`
   (`Divdf3/RoundExtra.lean`).

`divdf3_verified_at` combines them with `Satisfies.mono`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.divdf3`): the proofs run on the code alone (`Code.divdf3.prog`, from slot
0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Divdf3.lean`
states them for the harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `divdf3_not_wrong_post` refutes the
post with the result plus one (on `1.0 / 3.0`, result `0x3fd5555555555555`).
The bound 197 is the cost of the worst feasible path, and it is **tight**. The longest
syntactic path (208) needs two subnormal operands together with a subnormal result and
an exact rounding tie, which no input reaches; layer 1 proves the 197 directly
(`Divdf3/Annot.lean`'s variants, `Divdf3/Tight.lean`'s facts). `Divdf3.Worst.faults_at` runs
`a = 0x0000000780a645d3`, `b = 0x0000000012b3f6ba` (both subnormal) in the kernel: given
196 CUs it runs out, so `divdf3_not_cu196` refutes every bound below 197.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- `divdf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem divdf3Spec_feasible (p : Program) (e : Nat) : divdf3Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `__divdf3`, the same for every build: `divdf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def divdf3Sem : SemSpec := divdf3Spec.sem

/-- `__divdf3` meets `divdf3Spec`. -/
theorem divdf3_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divdf3) :
    Verified p e (divdf3Sem.withBound divdf3Spec.cuBound) :=
  show Verified p e divdf3Spec from {
  sat := (Divdf3.divdf3_impl_at p e h).mono (fun _ _ => trivial)
    (fun s s' _ h => by
      show AgreesNaN (div (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = Divdf3.divdf3Impl (s.regs 1) (s.regs 2) from h]
      exact Divdf3.divdf3Impl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := divdf3Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__divdf3` must meet `divdf3Sem`: this one does (within the harness bound). -/
theorem divdf3_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divdf3) :
    Correct p e divdf3Sem :=
  (divdf3_verified_at p e h).correct

/-! ## No vacuity -/

/-- `1.0 / 3.0` (`0x3ff0000000000000 / 0x4008000000000000 = 0x3fd5555555555555`), at slot
`e`. -/
def divdf3WitnessAt (e : Nat) : State :=
  argState e 197 0x3ff0000000000000#64 0x4008000000000000#64 0 0

/-- The result plus one. -/
def divdf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = div (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on `1.0 / 3.0` (the result is not a NaN). -/
theorem divdf3_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divdf3) :
    ¬ Correct p e { divdf3Sem with post := divdf3PostPlusOne } :=
  have hp : divdf3Spec.pre (divdf3WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := divdf3Spec) (divdf3_verified_at p e h).sat
    (divdf3_verified_at p e h).cuIndep (divdf3WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [divdf3Spec] at h
      have hv : div 0x3ff0000000000000#64 0x4008000000000000#64 = 0x3fd5555555555555#64 := by
        decide
      have h1 : AgreesNaN (div 0x3ff0000000000000#64 0x4008000000000000#64) (s'.regs 0) := h
      have h2 : s'.regs 0 = div 0x3ff0000000000000#64 0x4008000000000000#64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 197 holds: the worst feasible input runs out of
196 CUs, so the spec's bound is exact. -/
theorem divdf3_not_cu196_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divdf3) :
    ¬ Satisfies p e { divdf3Spec with cuBound := fun _ => 196 } :=
  Satisfies.refute_fault (Divdf3.Worst.witnessAt e 196)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl (argState_frames _ _ _ _ _ _)
    (Nat.le_refl _) (Divdf3.Worst.faults_at p e h)

end Builtins.Float
