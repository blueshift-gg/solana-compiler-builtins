import Sbpf.Triple
import Ieee754.Binary64.Cbrt
import Builtins.Float.Entry
import Builtins.Float.Cbrt.Layer1
import Builtins.Float.Cbrt.Agree
import Builtins.Witness
import Builtins.Float.Cbrt.Spec
import Builtins.Correct

/-!
# `cbrt`: f64 cube root (proved, for any program that holds its code)

ABI: the `f64`'s bits in `r1`, the result's in `r0`.

Contract: `r0` is the cube root of the argument, correctly rounded (nearest, ties to even;
`Binary64.cbrt`, `Ieee754/Binary64/Cbrt.lean`), which libm's `cbrt` does not promise:
`cbrt(-x) = -cbrt(x)`, `±0` and `±∞` unchanged, and a quiet NaN for a NaN
(`Binary64.AgreesQNaN`: the bytecode quiets the operand, keeping its payload).

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (`src/float/cbrt.rs`): a nonzero finite operand's magnitude is
`w·2^(3q - 3118)` with `2^52 ≤ w < 2^55` (the significand shifted up by `E mod 3`,
`q = (E + 2043) / 3`; a subnormal's by 1 and a multiple of 3). The seed and three integer
Newton steps on `w >> 13` give `⌊∛(w >> 13)⌋` or one more, one more Newton step from that
times `2^11` gives `⌊∛(w·2^20)⌋` or one more, corrected by the sign of `w·2^20 - z³` (exact
mod `2^64`) to `A`, with the remainder `R`; `B = (R·2^12) / ((3A² + R / A - 4) >> 17)` puts
`A·2^29 + B` at `⌊∛(w·2^107)⌋` or one above, and the sign of `w·2^107 - G³` for the odd
`G = A·2^29 + (B | 1)`, computed exactly in 29-bit pieces, picks the rounded root
`(G + 1) / 2` or one less (a cube root of an even integer is never an odd integer, so never
a rounding tie), added to the exponent field `q` and the sign.

Proof, in two layers:

1. `cbrt_impl_at` (`Builtins/Float/Cbrt/Layer1.lean`): the bytecode computes `cbrtImpl r1`
   (`Builtins/Float/Cbrt/Impl.lean`) within 142 CUs.
2. `cbrtImpl_agrees` (`Builtins/Float/Cbrt/Agree.lean`): the transcription agrees with
   `Binary64.cbrt`, from the Newton bounds (`Builtins/Float/CbrtMath.lean`), the bounds of
   the last 29 bits and the final test (`Builtins/Float/Cbrt/Math.lean`) and the model's
   rounding of its integer root.

No vacuity: `cbrt_not_wrong_post` refutes the post with the result plus one on `8.0`;
`cbrt_faults` runs the subnormal `0x40` (the last four steps of the normalization, 142 CUs)
in the kernel with 141 CUs, so `cbrt_not_cu141` refutes every bound below 142.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.cbrt`): the proofs run on the code alone (`Generated.Code.cbrt.prog`,
from slot 0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Cbrt.lean`
states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `cbrtSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem cbrtSpec_feasible (p : Program) (e : Nat) : cbrtSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `cbrt`, the same for every build: `cbrtSpec` without its bound
(`Builtins/Correct.lean`). -/
def cbrtSem : SemSpec := cbrtSpec.sem

/-- `cbrt` meets `cbrtSpec`: layer 1 (`cbrt_impl_at`) and layer 2 (`cbrtImpl_agrees`). -/
theorem cbrt_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrt) :
    Verified p e (cbrtSem.withBound cbrtSpec.cuBound) :=
  show Verified p e cbrtSpec from {
  sat := (cbrt_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [cbrtImplSpec] at h
      simp only [cbrtSpec]
      rw [h]
      exact cbrtImpl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := cbrtSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `cbrt` must meet `cbrtSem`: this one does (within the harness bound). -/
theorem cbrt_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrt) :
    Correct p e cbrtSem :=
  (cbrt_verified_at p e h).correct

/-! ## No vacuity -/

/-- `∛8 = 2` in f64 (`0x4020000000000000 ↦ 0x4000000000000000`). -/
def cbrtWitnessAt (e : Nat) : State :=
  argState e 142 0x4020000000000000#64 0 0 0

/-- The result plus one. -/
def cbrtPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = Binary64.cbrt (s.regs 1) + 1

/-- The model's `∛8` is `2`. -/
theorem cbrt_eight : Binary64.cbrt 0x4020000000000000#64 = 0x4000000000000000#64 := by
  decide +kernel

-- The linter walks the `decide +kernel` term below and runs out of recursion depth.
set_option linter.constructorNameAsVariable false in
theorem cbrt_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrt) :
    ¬ Correct p e { cbrtSem with post := cbrtPostPlusOne } :=
  have hp : cbrtSpec.pre (cbrtWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := cbrtSpec) (cbrt_verified_at p e h).sat (cbrt_verified_at p e h).cuIndep (cbrtWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      have hr : (cbrtWitnessAt e).regs 1 = 0x4020000000000000#64 := by simp [cbrtWitnessAt, argState]
      dsimp only [cbrtSpec] at h
      dsimp only [cbrtPostPlusOne] at h'
      rw [hr] at h h'
      rw [cbrt_eight] at h h'
      rw [h'] at h
      revert h; decide +kernel

/-- With 141 CUs the worst input `0x40` runs out before it returns (the code alone, from slot 0). -/
theorem cbrt_faults_local :
    (runRet Generated.Code.cbrt.prog 300 (argState 0 141 0x40#64 0 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 141 CUs the worst input `0x40` runs out before it returns, wherever a program holds the code. -/
theorem cbrt_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrt) :
    (runRet p 300 (argState e 141 0x40#64 0 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 141 0x40#64 0 0 0) cbrt_leaf h rfl (argState_frames _ _ _ _ _ _)
    rfl cbrt_faults_local trivial

/-- No spec bound below 142 holds: the worst input runs out of 141 CUs, so the spec's bound
is exact. -/
theorem cbrt_not_cu141_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.cbrt) :
    ¬ Satisfies p e { cbrtSpec with cuBound := fun _ => 141 } :=
  Satisfies.refute_fault (argState e 141 0x40#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (cbrt_faults_at p e h)

end Builtins.Float
