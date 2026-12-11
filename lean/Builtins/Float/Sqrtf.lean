import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary32.Sqrt
import Builtins.Float.Entry
import Builtins.Float.Sqrtf.Layer1
import Builtins.Float.Sqrtf.Math
import Builtins.NoVacuity
import Builtins.Float.Sqrtf.Spec
import Builtins.Correct

/-!
# `sqrtf`: f32 square root (proved)

ABI: the `f32` in the low half of `r1` (the high half may hold anything), the result's bits
in `r0`, zero-extended: LLVM's callers take a softened `float` libcall result as `zeroext`
(an `f32` Rust return type would leave the high half undefined, so `src/float/sqrtf.rs`
returns `u64`).

Contract: the low half of `r0` is IEEE 754-2019 `squareRoot` of the argument
(`Binary32.sqrt`, `Ieee754/Binary32/Sqrt.lean`): correctly rounded, `-0 ↦ -0`,
`+∞ ↦ +∞`, and a quiet NaN for a NaN, `-∞` or a negative number
(`Binary32.AgreesQNaN`: the bytecode quiets a NaN operand, keeping its payload, and
returns `0x7fc00000` otherwise); the high half is zero.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (`src/float/sqrtf.rs`): a positive finite operand is `h·2^(2j)` with
`2^52 ≤ h < 2^54` (the significand shifted up by 29, doubled for an odd unbiased exponent;
a subnormal one by 29 plus an even count); the seed and three integer Newton steps of
`sqrt` (`isqrt54`) give `⌊√h⌋` or one more, the square test corrects it, and
`(⌊√h⌋ + 4) >> 3` is the rounded 24-bit root (`√h` has three more bits than the result, and
is never at a rounding midpoint).

Proof, in two layers:

1. `sqrtf_impl` (`Builtins/Float/Sqrtf/Layer1.lean`): the bytecode computes `sqrtfImpl r1`
   (`Builtins/Float/Sqrtf/Impl.lean`) within 60 CUs.
2. `sqrtfImpl_agrees` (`Builtins/Float/Sqrtf/Math.lean`): the transcription is below `2^32`
   and agrees with `Binary32.sqrt`, from the Newton bounds and the model's rounding of its
   integer root shared with `sqrt` (`Builtins/Float/SqrtMath.lean`) and `sqrtf_round`.

No vacuity: `sqrtf_not_wrong_post` refutes the post with the result plus one on `4.0`;
`sqrtf_faults` runs the subnormal `0x2` (`2^-148`: three steps of the normalization and no
correction, 60 CUs) in the kernel with 59 CUs, so `sqrtf_not_cu59` refutes every bound
below 60.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `sqrtfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem sqrtfSpec_feasible : sqrtfSpec.Feasible Generated.program sqrtfEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- The semantics of `sqrtf`, the same for every build: `sqrtfSpec` without its bound
(`Builtins/Correct.lean`). -/
def sqrtfSem : SemSpec := sqrtfSpec.sem

/-- `sqrtf` meets `sqrtfSpec`: layer 1 (`sqrtf_impl`) and layer 2 (`sqrtfImpl_agrees`). -/
theorem sqrtf_verified : Verified Generated.program sqrtfEntry (sqrtfSem.withBound sqrtfSpec.cuBound) :=
  show Verified Generated.program sqrtfEntry sqrtfSpec from {
  sat := sqrtf_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [sqrtfImplSpec] at h
      simp only [sqrtfSpec]
      rw [h]
      exact sqrtfImpl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := sqrtfSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `sqrtf` must meet `sqrtfSem`: this one does (within the harness bound). -/
theorem sqrtf_correct : Correct Generated.program sqrtfEntry sqrtfSem :=
  sqrtf_verified.correct

/-! ## No vacuity -/

/-- `√4 = 2` in f32 (`0x40800000 ↦ 0x40000000`). -/
def sqrtfWitness : State :=
  argState sqrtfEntry 60 0x40800000#64 0 0 0

/-- The result plus one. -/
def sqrtfPostPlusOne (s s' : State) : Prop :=
  f32Arg (s'.regs 0) = Binary32.sqrt (f32Arg (s.regs 1)) + 1

/-- The model's `√4` is `2`: the transcription gives `2`, which is not a NaN. -/
theorem sqrtf_four : Binary32.sqrt (f32Arg 0x40800000#64) = 0x40000000#32 := by
  have h := (sqrtfImpl_agrees 0x40800000#64).2
  have hi : f32Arg (sqrtfImpl 0x40800000#64) = 0x40000000#32 := by decide
  rw [hi] at h
  unfold Binary32.AgreesQNaN at h
  split at h
  · revert h; decide
  · exact h.symm

theorem sqrtf_not_wrong_post :
    ¬ Correct Generated.program sqrtfEntry { sqrtfSem with post := sqrtfPostPlusOne } :=
  have hp : sqrtfSpec.pre sqrtfWitness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := sqrtfSpec) sqrtf_verified.sat sqrtf_verified.cuIndep sqrtfWitness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [sqrtfSpec] at h
      have h1 : Binary32.AgreesQNaN (Binary32.sqrt (f32Arg 0x40800000#64)) (f32Arg (s'.regs 0)) :=
        h.2
      have h2 : f32Arg (s'.regs 0) = Binary32.sqrt (f32Arg 0x40800000#64) + 1 := h'
      rw [sqrtf_four] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- With 59 CUs the worst input `0x2` runs out before it returns. -/
theorem sqrtf_faults :
    (runRet Generated.program 300 (argState sqrtfEntry 59 0x2#64 0 0 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- No spec bound below 60 holds: the worst feasible input runs out of 59 CUs, so the
spec's bound is exact. -/
theorem sqrtf_not_cu59 :
    ¬ Satisfies Generated.program sqrtfEntry { sqrtfSpec with cuBound := fun _ => 59 } :=
  Satisfies.refute_fault (argState sqrtfEntry 59 0x2#64 0 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) sqrtf_faults

end Builtins.Float
