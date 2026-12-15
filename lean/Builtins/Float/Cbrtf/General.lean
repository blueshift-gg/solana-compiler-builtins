import Sbpf.Triple
import Ieee754.Binary32.Cbrt
import Builtins.Float.Entry
import Builtins.Float.Cbrtf.Layer1
import Builtins.Float.Cbrtf.Math
import Builtins.Witness
import Builtins.Float.Cbrtf.Spec
import Builtins.Correct

/-!
# `cbrtf`: f32 cube root (proved, for any program that holds its code)

ABI: the `f32` in the low half of `r1` (the high half may hold anything), the result's bits
in `r0`, zero-extended: LLVM's callers take a softened `float` libcall result as `zeroext`
(an `f32` Rust return type would leave the high half undefined, so `src/float/cbrtf.rs`
returns `u64`).

Contract: the low half of `r0` is the cube root of the argument, correctly rounded
(nearest, ties to even; `Binary32.cbrt`, `Ieee754/Binary32/Cbrt.lean`), which libm's
`cbrtf` does not promise: `cbrt(-x) = -cbrt(x)`, `±0` and `±∞` unchanged, and a quiet NaN
for a NaN (`Binary32.AgreesQNaN`: the bytecode quiets the operand, keeping its payload);
the high half is zero.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (`src/float/cbrtf.rs`): a nonzero finite operand's magnitude is
`w·2^(3q - 238)` with `2^39 ≤ w < 2^42` (the significand shifted up by `16 + (E + 23) mod 3`,
`q = (E + 23) / 3`; a subnormal's by 19 and a multiple of 3). The seed and three integer
Newton steps give `⌊∛w⌋` or one more, one more Newton step from that times `2^11` gives
`⌊∛(w·2^33)⌋` or one more, the sign of `(w << 33) - z³` (exact mod `2^64`) corrects it,
and `(z + 1) >> 1` is the rounded 24-bit root (a cube root of an even integer is never an
odd integer, so never a rounding tie), under the exponent field `q + 76`, with the sign.

Proof, in two layers:

1. `cbrtf_impl_at` (`Builtins/Float/Cbrtf/Layer1.lean`): the bytecode computes `cbrtfImpl r1`
   (`Builtins/Float/Cbrtf/Impl.lean`) within 75 CUs.
2. `cbrtfImpl_agrees` (`Builtins/Float/Cbrtf/Math.lean`): the transcription is below `2^32`
   and agrees with `Binary32.cbrt`, from the Newton bounds and the model's rounding of its
   integer root (`Builtins/Float/CbrtMath.lean`).

No vacuity: `cbrtf_not_wrong_post` refutes the post with the result plus one on `8.0`;
`cbrtf_faults` runs the subnormal `0x3` (`3·2^-149`: all three steps of the normalization,
75 CUs) in the kernel with 74 CUs, so `cbrtf_not_cu74` refutes every bound below 75.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.cbrtf`): the proofs run on the code alone (`Generated.Code.cbrtf.prog`,
from slot 0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Cbrtf.lean`
states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `cbrtfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem cbrtfSpec_feasible (p : Program) (e : Nat) : cbrtfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `cbrtf`, the same for every build: `cbrtfSpec` without its bound
(`Builtins/Correct.lean`). -/
def cbrtfSem : SemSpec := cbrtfSpec.sem

/-- `cbrtf` meets `cbrtfSpec`: layer 1 (`cbrtf_impl_at`) and layer 2 (`cbrtfImpl_agrees`). -/
theorem cbrtf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrtf) :
    Verified p e (cbrtfSem.withBound cbrtfSpec.cuBound) :=
  show Verified p e cbrtfSpec from {
  sat := (cbrtf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [cbrtfImplSpec] at h
      simp only [cbrtfSpec]
      rw [h]
      exact cbrtfImpl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := cbrtfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `cbrtf` must meet `cbrtfSem`: this one does (within the harness bound). -/
theorem cbrtf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrtf) :
    Correct p e cbrtfSem :=
  (cbrtf_verified_at p e h).correct

/-! ## No vacuity -/

/-- `∛8 = 2` in f32 (`0x41000000 ↦ 0x40000000`). -/
def cbrtfWitnessAt (e : Nat) : State :=
  argState e 75 0x41000000#64 0 0 0

/-- The result plus one. -/
def cbrtfPostPlusOne (s s' : State) : Prop :=
  f32Arg (s'.regs 0) = Binary32.cbrt (f32Arg (s.regs 1)) + 1

/-- The model's `∛8` is `2`. -/
theorem cbrtf_eight : Binary32.cbrt (f32Arg 0x41000000#64) = 0x40000000#32 := by
  decide +kernel

-- The linter walks the `decide +kernel` term below and runs out of recursion depth.
set_option linter.constructorNameAsVariable false in
theorem cbrtf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrtf) :
    ¬ Correct p e { cbrtfSem with post := cbrtfPostPlusOne } :=
  have hp : cbrtfSpec.pre (cbrtfWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := cbrtfSpec) (cbrtf_verified_at p e h).sat (cbrtf_verified_at p e h).cuIndep (cbrtfWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      have hr : (cbrtfWitnessAt e).regs 1 = 0x41000000#64 := by simp [cbrtfWitnessAt, argState]
      dsimp only [cbrtfSpec] at h
      dsimp only [cbrtfPostPlusOne] at h'
      rw [hr] at h h'
      obtain ⟨_, h1⟩ := h
      rw [cbrtf_eight] at h1 h'
      rw [h'] at h1
      revert h1; decide +kernel

/-- With 74 CUs the worst input `0x3` runs out before it returns (the code alone, from slot 0). -/
theorem cbrtf_faults_local :
    (runRet Generated.Code.cbrtf.prog 300 (argState 0 74 0x3#64 0 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 74 CUs the worst input `0x3` runs out before it returns, wherever a program holds the code. -/
theorem cbrtf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrtf) :
    (runRet p 300 (argState e 74 0x3#64 0 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 74 0x3#64 0 0 0) cbrtf_leaf h rfl (argState_frames _ _ _ _ _ _)
    rfl cbrtf_faults_local trivial

/-- No spec bound below 75 holds: the worst input runs out of 74 CUs, so the spec's bound
is exact. -/
theorem cbrtf_not_cu74_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrtf) :
    ¬ Satisfies p e { cbrtfSpec with cuBound := fun _ => 74 } :=
  Satisfies.refute_fault (argState e 74 0x3#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (cbrtf_faults_at p e h)

end Builtins.Float
