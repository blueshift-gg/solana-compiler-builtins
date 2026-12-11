import Sbpf.Triple
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64.Cbrt
import Builtins.Float.Entry
import Builtins.Float.Cbrt.Layer1
import Builtins.Float.Cbrt.Agree
import Builtins.NoVacuity
import Builtins.Float.Cbrt.Spec
import Builtins.Correct

/-!
# `cbrt`: f64 cube root (proved)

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

1. `cbrt_impl` (`Builtins/Float/Cbrt/Layer1.lean`): the bytecode computes `cbrtImpl r1`
   (`Builtins/Float/Cbrt/Impl.lean`) within 142 CUs.
2. `cbrtImpl_agrees` (`Builtins/Float/Cbrt/Agree.lean`): the transcription agrees with
   `Binary64.cbrt`, from the Newton bounds (`Builtins/Float/CbrtMath.lean`), the bounds of
   the last 29 bits and the final test (`Builtins/Float/Cbrt/Math.lean`) and the model's
   rounding of its integer root.

No vacuity: `cbrt_not_wrong_post` refutes the post with the result plus one on `8.0`;
`cbrt_faults` runs the subnormal `0x40` (the last four steps of the normalization, 142 CUs)
in the kernel with 141 CUs, so `cbrt_not_cu141` refutes every bound below 142.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `cbrtSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem cbrtSpec_feasible : cbrtSpec.Feasible Generated.program cbrtEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- The semantics of `cbrt`, the same for every build: `cbrtSpec` without its bound
(`Builtins/Correct.lean`). -/
def cbrtSem : SemSpec := cbrtSpec.sem

/-- `cbrt` meets `cbrtSpec`: layer 1 (`cbrt_impl`) and layer 2 (`cbrtImpl_agrees`). -/
theorem cbrt_verified : Verified Generated.program cbrtEntry (cbrtSem.withBound cbrtSpec.cuBound) :=
  show Verified Generated.program cbrtEntry cbrtSpec from {
  sat := cbrt_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [cbrtImplSpec] at h
      simp only [cbrtSpec]
      rw [h]
      exact cbrtImpl_agrees _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := cbrtSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `cbrt` must meet `cbrtSem`: this one does (within the harness bound). -/
theorem cbrt_correct : Correct Generated.program cbrtEntry cbrtSem :=
  cbrt_verified.correct

/-! ## No vacuity -/

/-- `∛8 = 2` in f64 (`0x4020000000000000 ↦ 0x4000000000000000`). -/
def cbrtWitness : State :=
  argState cbrtEntry 142 0x4020000000000000#64 0 0 0

/-- The result plus one. -/
def cbrtPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = Binary64.cbrt (s.regs 1) + 1

/-- The model's `∛8` is `2`. -/
theorem cbrt_eight : Binary64.cbrt 0x4020000000000000#64 = 0x4000000000000000#64 := by
  decide +kernel

-- The linter walks the `decide +kernel` term below and runs out of recursion depth.
set_option linter.constructorNameAsVariable false in
theorem cbrt_not_wrong_post :
    ¬ Correct Generated.program cbrtEntry { cbrtSem with post := cbrtPostPlusOne } :=
  have hp : cbrtSpec.pre cbrtWitness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := cbrtSpec) cbrt_verified.sat cbrt_verified.cuIndep cbrtWitness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      have hr : cbrtWitness.regs 1 = 0x4020000000000000#64 := by simp [cbrtWitness, argState]
      dsimp only [cbrtSpec] at h
      dsimp only [cbrtPostPlusOne] at h'
      rw [hr] at h h'
      rw [cbrt_eight] at h h'
      rw [h'] at h
      revert h; decide +kernel

/-- With 141 CUs the worst input `0x40` runs out before it returns. -/
theorem cbrt_faults :
    (runRet Generated.program 300 (argState cbrtEntry 141 0x40#64 0 0 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- No spec bound below 142 holds: the worst input runs out of 141 CUs, so the spec's bound
is exact. -/
theorem cbrt_not_cu141 :
    ¬ Satisfies Generated.program cbrtEntry { cbrtSpec with cuBound := fun _ => 141 } :=
  Satisfies.refute_fault (argState cbrtEntry 141 0x40#64 0 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) cbrt_faults

end Builtins.Float
