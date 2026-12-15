import Sbpf.Triple
import Ieee754.Binary64.Sqrt
import Builtins.Float.Entry
import Builtins.Float.Sqrt.Layer1
import Builtins.Float.Sqrt.Math
import Builtins.Witness
import Builtins.Float.Sqrt.Spec
import Builtins.Correct

/-!
# `sqrt`: f64 square root (proved, for any program that holds its code)

ABI: the operand's bits in `r1`, the result's in `r0` (LLVM's `llvm.sqrt.f64` libcall; the
harness calls the `sqrt` symbol through a black-boxed function pointer).

Contract: `r0` is IEEE 754-2019 `squareRoot` of `r1` (`Binary64.sqrt`,
`Ieee754/Binary64/Sqrt.lean`): correctly rounded (a square root is never a tie), `-0 ↦ -0`,
`+∞ ↦ +∞`, and a quiet NaN for a NaN, `-∞` or a negative number (`AgreesQNaN`: the bytecode
quiets a NaN operand, keeping its payload, and returns `0x7ff8000000000000` otherwise).

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (`src/float/sqrt.rs`): a positive finite operand is `h·2^(2j)` with
`2^52 ≤ h < 2^54` (a normal significand, doubled for an odd unbiased exponent; a subnormal
one shifted up by an even count); the seed `h / (3·2^26) + 3·2^24` and three integer Newton
steps give `y`, `⌊√h⌋` or one more; one Karatsuba step (`q1 = ⌊(h + 2y - y²)·2^26 / 2y⌋`)
gives the 53-bit root `s` and its remainder `r` with `h·2^52 = s² + r`, `-s < r ≤ 3s + 2`,
so the rounded root is `s + [r > s]`; the exponent field is added on top.

Proof, in two layers:

1. `sqrt_impl_at` (`Builtins/Float/Sqrt/Layer1.lean`): the bytecode computes `sqrtImpl r1`
   (`Builtins/Float/Sqrt/Impl.lean`) within 78 CUs.
2. `sqrtImpl_agrees` (`Builtins/Float/Sqrt/Math.lean`): `AgreesQNaN (sqrt x) (sqrtImpl x)`,
   from the Newton bounds (`sqrtY3_bounds`), the Karatsuba step (`sqrt_karatsuba`) and the
   model's rounding of its integer root (`sqrt_rne`) in `Builtins/Float/SqrtMath.lean`.

No vacuity: `sqrt_not_wrong_post` refutes the post with the result plus one on `4.0`;
`sqrt_faults_local` runs the subnormal `0x40` (`2^-1068`: four steps of the normalization and a
result that does not round up, 78 CUs) in the kernel with 77 CUs, so `sqrt_not_cu77`
refutes every bound below 78.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.sqrt`): the proofs run on the code alone (`Generated.Code.sqrt.prog`,
from slot 0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Sqrt.lean`
states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- `sqrtSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem sqrtSpec_feasible (p : Program) (e : Nat) : sqrtSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `sqrt`, the same for every build: `sqrtSpec` without its bound
(`Builtins/Correct.lean`). -/
def sqrtSem : SemSpec := sqrtSpec.sem

/-- `sqrt` meets `sqrtSpec`: layer 1 (`sqrt_impl_at`) and layer 2 (`sqrtImpl_agrees`). -/
theorem sqrt_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.sqrt) :
    Verified p e (sqrtSem.withBound sqrtSpec.cuBound) :=
  show Verified p e sqrtSpec from {
  sat := (sqrt_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [sqrtImplSpec] at h
      simp only [sqrtSpec]
      rw [h]
      exact sqrtImpl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := sqrtSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `sqrt` must meet `sqrtSem`: this one does (within the harness bound). -/
theorem sqrt_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.sqrt) :
    Correct p e sqrtSem :=
  (sqrt_verified_at p e h).correct

/-! ## No vacuity -/

/-- `√4 = 2` (`0x4010000000000000 ↦ 0x4000000000000000`), at slot `e`. -/
def sqrtWitnessAt (e : Nat) : State :=
  argState e 78 0x4010000000000000#64 0 0 0

/-- The result plus one. -/
def sqrtPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = sqrt (s.regs 1) + 1

/-- The model's `√4` is `2`: the bytecode's transcription gives `2`, which is not a NaN. -/
theorem sqrt_four : sqrt 0x4010000000000000#64 = 0x4000000000000000#64 := by
  have h := sqrtImpl_agrees 0x4010000000000000#64
  have hi : sqrtImpl 0x4010000000000000#64 = 0x4000000000000000#64 := by decide
  rw [hi] at h
  unfold AgreesQNaN at h
  split at h
  · revert h; decide
  · exact h.symm

theorem sqrt_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.sqrt) :
    ¬ Correct p e { sqrtSem with post := sqrtPostPlusOne } :=
  have hp : sqrtSpec.pre (sqrtWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := sqrtSpec) (sqrt_verified_at p e h).sat (sqrt_verified_at p e h).cuIndep
    (sqrtWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [sqrtSpec] at h
      have h1 : AgreesQNaN (sqrt 0x4010000000000000#64) (s'.regs 0) := h
      have h2 : s'.regs 0 = sqrt 0x4010000000000000#64 + 1 := h'
      rw [sqrt_four] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- With 77 CUs the worst input `0x40` runs out before it returns (the code alone, from slot
0). -/
theorem sqrt_faults_local :
    (runRet Generated.Code.sqrt.prog 300 (argState 0 77 0x40#64 0 0 0)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 77 CUs the worst input `0x40` runs out before it returns, wherever a program holds
the code. -/
theorem sqrt_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.sqrt) :
    (runRet p 300 (argState e 77 0x40#64 0 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 77 0x40#64 0 0 0) sqrt_leaf h rfl (argState_frames _ _ _ _ _ _)
    rfl sqrt_faults_local trivial

/-- No spec bound below 78 holds: the worst feasible input runs out of 77 CUs, so the
spec's bound is exact. -/
theorem sqrt_not_cu77_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.sqrt) :
    ¬ Satisfies p e { sqrtSpec with cuBound := fun _ => 77 } :=
  Satisfies.refute_fault (argState e 77 0x40#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (sqrt_faults_at p e h)

end Builtins.Float
