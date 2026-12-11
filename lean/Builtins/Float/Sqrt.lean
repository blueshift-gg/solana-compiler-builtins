import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Sqrt
import Builtins.Float.Entry
import Builtins.Float.Sqrt.Layer1
import Builtins.Float.Sqrt.Math
import Builtins.NoVacuity
import Builtins.Float.Sqrt.Spec
import Builtins.Correct

/-!
# `sqrt`: f64 square root (proved)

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

1. `sqrt_impl` (`Builtins/Float/Sqrt/Layer1.lean`): the bytecode computes `sqrtImpl r1`
   (`Builtins/Float/Sqrt/Impl.lean`) within 78 CUs.
2. `sqrtImpl_agrees` (`Builtins/Float/Sqrt/Math.lean`): `AgreesQNaN (sqrt x) (sqrtImpl x)`,
   from the Newton bounds (`sqrtY3_bounds`), the Karatsuba step (`sqrt_karatsuba`) and the
   model's rounding of its integer root (`sqrt_rne`) in `Builtins/Float/SqrtMath.lean`.

No vacuity: `sqrt_not_wrong_post` refutes the post with the result plus one on `4.0`;
`sqrt_faults` runs the subnormal `0x40` (`2^-1068`: four steps of the normalization and a
result that does not round up, 78 CUs) in the kernel with 77 CUs, so `sqrt_not_cu77`
refutes every bound below 78.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- `sqrtSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem sqrtSpec_feasible : sqrtSpec.Feasible Generated.program sqrtEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- The semantics of `sqrt`, the same for every build: `sqrtSpec` without its bound
(`Builtins/Correct.lean`). -/
def sqrtSem : SemSpec := sqrtSpec.sem

/-- `sqrt` meets `sqrtSpec`: layer 1 (`sqrt_impl`) and layer 2 (`sqrtImpl_agrees`). -/
theorem sqrt_verified : Verified Generated.program sqrtEntry (sqrtSem.withBound sqrtSpec.cuBound) :=
  show Verified Generated.program sqrtEntry sqrtSpec from {
  sat := sqrt_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [sqrtImplSpec] at h
      simp only [sqrtSpec]
      rw [h]
      exact sqrtImpl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := sqrtSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `sqrt` must meet `sqrtSem`: this one does (within the harness bound). -/
theorem sqrt_correct : Correct Generated.program sqrtEntry sqrtSem :=
  sqrt_verified.correct

/-! ## No vacuity -/

/-- `√4 = 2` (`0x4010000000000000 ↦ 0x4000000000000000`). -/
def sqrtWitness : State :=
  argState sqrtEntry 78 0x4010000000000000#64 0 0 0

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

theorem sqrt_not_wrong_post :
    ¬ Correct Generated.program sqrtEntry { sqrtSem with post := sqrtPostPlusOne } :=
  have hp : sqrtSpec.pre sqrtWitness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := sqrtSpec) sqrt_verified.sat sqrt_verified.cuIndep sqrtWitness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [sqrtSpec] at h
      have h1 : AgreesQNaN (sqrt 0x4010000000000000#64) (s'.regs 0) := h
      have h2 : s'.regs 0 = sqrt 0x4010000000000000#64 + 1 := h'
      rw [sqrt_four] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- With 77 CUs the worst input `0x40` runs out before it returns. -/
theorem sqrt_faults :
    (runRet Generated.program 300 (argState sqrtEntry 77 0x40#64 0 0 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- No spec bound below 78 holds: the worst feasible input runs out of 77 CUs, so the
spec's bound is exact. -/
theorem sqrt_not_cu77 :
    ¬ Satisfies Generated.program sqrtEntry { sqrtSpec with cuBound := fun _ => 77 } :=
  Satisfies.refute_fault (argState sqrtEntry 77 0x40#64 0 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) sqrt_faults

end Builtins.Float
