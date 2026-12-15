import Sbpf.Triple
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.Divsf3.Layer1
import Builtins.Float.Divsf3.Math
import Builtins.Float.Divsf3.Worst
import Builtins.Witness
import Builtins.Float.Divsf3.Spec
import Builtins.Correct

/-!
# `__divsf3`: f32 division (proved, for any program that holds its code)

ABI: the f32 operands in the low halves of `r1` (`a`) and `r2` (`b`), the high halves
anything; the f32 result in `r0`, zero-extended (`src/float/divsf3.rs` returns `u64`).

Contract: `r0` is `Binary32.div` of the low halves, bit for bit, zero-extended: rounded
to nearest, ties to even, with subnormal results, overflow to `±∞`, signed zeros,
`x / ±0 = ±∞` for a nonzero `x`, and `Binary32.nanBits` (`0x7fc00000`, `f32::NAN`) for every
NaN result (a NaN operand, `0 / 0`, `∞ / ∞`).

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

Proof, in two layers:

1. `Divsf3.divsf3_impl_at` (`Builtins/Float/Divsf3/Layer1.lean`, with the annotation in
   `Divsf3/Annot.lean` and the obligations in `Divsf3/Obl.lean`): the bytecode returns
   `divsf3Impl (r1) (r2)`, the transcription of `src/float/divsf3.rs` in `Divsf3/Impl.lean`,
   within 84 CUs.
2. `Divsf3.divsf3Impl_eq` (`Divsf3/Math.lean`): `divsf3Impl a b` is
   `(Binary32.div (f32Arg a) (f32Arg b)).setWidth 64` for all `a`, `b`, a pure statement
   about the reference model. The quotient `⌊N·2^24 / D⌋` of the normalized significands
   (`Divsf3/Norm.lean`), with its sticky bit, rounds to the model's `roundRat`
   (`Divsf3/Round.lean`); the packing of a normal result is `((Q + 1) >> 1) + e`, since a
   quotient of two 24-bit significands is never a tie at its last bit, and a subnormal
   result rounds `2Q + sticky` off by `2 - eI` bits (`Divsf3/Tail.lean`).

`divsf3_verified_at` combines them with `Satisfies.mono`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.divsf3`): the proofs run on the code alone (`Code.divsf3.prog`, from slot
0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Divsf3.lean`
states them for the harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `divsf3_not_wrong_post_at` refutes the post
with the result plus one (on `1.0 / 3.0`, result `0x3eaaaaab`). The bound 84 is the cost
of the worst feasible path, and it is **tight**: `Divsf3.Worst.faults_at` runs
`a = 0x104`, `b = 0x38500000` in the kernel, which runs out of 83 CUs, so
`divsf3_not_cu83_at` refutes every bound below 84.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `divsf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem divsf3Spec_feasible (p : Program) (e : Nat) : divsf3Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `__divsf3`, the same for every build: `divsf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def divsf3Sem : SemSpec := divsf3Spec.sem

/-- `__divsf3` meets `divsf3Spec`. -/
theorem divsf3_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divsf3) :
    Verified p e (divsf3Sem.withBound divsf3Spec.cuBound) :=
  show Verified p e divsf3Spec from {
  sat := (Divsf3.divsf3_impl_at p e h).mono (fun _ _ => trivial)
    (fun s s' _ h => by
      show s'.regs 0 = (Binary32.div (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64
      rw [show s'.regs 0 = Divsf3.divsf3Impl (s.regs 1) (s.regs 2) from h]
      exact Divsf3.divsf3Impl_eq _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := divsf3Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__divsf3` must meet `divsf3Sem`: this one does (within the harness bound). -/
theorem divsf3_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divsf3) :
    Correct p e divsf3Sem :=
  (divsf3_verified_at p e h).correct

/-! ## No vacuity -/

/-- `1.0 / 3.0` (`0x3f800000 / 0x40400000 = 0x3eaaaaab`), at slot `e`. -/
def divsf3WitnessAt (e : Nat) : State :=
  argState e 84 0x3f800000#64 0x40400000#64 0 0

/-- The result plus one. -/
def divsf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.div (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64 + 1

/-- The post with the result plus one fails on `1.0 / 3.0`. -/
theorem divsf3_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divsf3) :
    ¬ Correct p e { divsf3Sem with post := divsf3PostPlusOne } :=
  have hp : divsf3Spec.pre (divsf3WitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := divsf3Spec) (divsf3_verified_at p e h).sat
    (divsf3_verified_at p e h).cuIndep (divsf3WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [divsf3Spec] at h
      dsimp only [divsf3PostPlusOne] at h'
      rw [h] at h'
      revert h'; decide_pc

/-- No spec bound below 84 holds: the worst feasible input runs out of 83 CUs, so the
spec's bound is exact. -/
theorem divsf3_not_cu83_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.divsf3) :
    ¬ Satisfies p e { divsf3Spec with cuBound := fun _ => 83 } :=
  Satisfies.refute_fault (Divsf3.Worst.witnessAt e 83)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl (argState_frames _ _ _ _ _ _)
    (Nat.le_refl _) (Divsf3.Worst.faults_at p e h)

end Builtins.Float
