import Sbpf.Triple
import Ieee754.Binary64.Fma
import Builtins.Float.Entry
import Builtins.Float.Fma.Layer1
import Builtins.Float.Fma.Math
import Builtins.Witness
import Builtins.Float.Fma.Spec
import Builtins.Float.Fma.Worst
import Builtins.Correct

/-!
# `fma`: f64 fused multiply-add (proved, for any program that holds its code)

ABI: the `f64`s `x`, `y`, `z` in `r1`, `r2`, `r3`, the result's bits in `r0`.

Contract: `r0` is IEEE 754-2019 `fusedMultiplyAdd` (`Binary64.fma`,
`Ieee754/Binary64/Fma.lean`): `x · y + z` computed exactly and rounded once to nearest, ties
to even, with overflow to `±∞`, gradual underflow and the signed zeros of an exact zero sum
(`+0`, or `-0` for two negative zero terms); a quiet NaN for a NaN operand, `∞ · 0` (even
with a NaN `z`) and `∞ - ∞` (`AgreesQNaN`): `z` itself for a quiet NaN `z` and finite
factors, else `0x7ff8000000000000`.

The function spills to its own frame (on the special operands' path: `|z|` and the
unpacked factors' fields), so its `pre` is `FrameOk`, which every call entry meets; it makes
no call.

The bytecode (`src/float/fma.rs`): the product's significand `m_x · m_y` (exact, 106 bits,
from 32-bit halves) and `z`'s are placed in 128-bit words at `p = m_x·m_y·2^19` and
`q = m_z·2^72` (subnormal operands unpacked to their fraction at exponent 1, without
normalizing), the one whose last bit has the smaller exponent shifted right by the
difference with the bits shifted out ORed into its last bit, the two added or subtracted
(negated if negative), the sum's top word (with the low word as a sticky bit) normalized to
`[2^61, 2^62)`, and rounded once (9 bits for a normal result, more for a subnormal one). For
`z = ±0` (finite nonzero factors) the product is the sum, normalized and rounded at its own
exponent, with no alignment or addition.

Proof, in two layers:

1. `fma_impl_at` (`Builtins/Float/Fma/Layer1.lean`): the bytecode computes `fmaImpl r1 r2 r3`
   (`Builtins/Float/Fma/Impl.lean`) within 249 CUs, cut at the joins
   (`Builtins/Float/Fma/Annot.lean`); the variants are the longest paths, since the longest
   path through the function is feasible.
2. `fmaImpl_agrees` (`Builtins/Float/Fma/Math.lean`): the transcription agrees with
   `Binary64.fma`.

No vacuity: `fma_not_wrong_post` refutes the post with the result plus one on
`1.5 · 2 + 0.5 = 3.5`; `fma_faults_local` (`Builtins/Float/Fma/Worst.lean`) runs the costliest
input (249 CUs) in the kernel with 248 CUs, so `fma_not_cu248` refutes every bound below 249.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fma`): the proofs run on the code alone (`Generated.Code.fma.prog`,
from slot 0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Fma.lean`
states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64 Builtins.Float.Fma

/-- `fmaSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmaSpec_feasible (p : Program) (e : Nat) : fmaSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _))
    (by decide_pc)

/-- The semantics of `fma`, the same for every build: `fmaSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmaSem : SemSpec := fmaSpec.sem

/-- `fma` meets `fmaSpec`: layer 1 (`fma_impl_at`) and layer 2 (`fmaImpl_agrees`). -/
theorem fma_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fma) :
    Verified p e (fmaSem.withBound fmaSpec.cuBound) :=
  show Verified p e fmaSpec from {
  sat := (fma_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fmaImplSpec] at h
      simp only [fmaSpec]
      rw [h]
      exact fmaImpl_agrees _ _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmaSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fma` must meet `fmaSem`: this one does (within the harness bound). -/
theorem fma_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fma) :
    Correct p e fmaSem :=
  (fma_verified_at p e h).correct

/-! ## No vacuity -/

/-- `1.5 · 2 + 0.5 = 3.5` in f64. -/
def fmaWitnessAt (e : Nat) : State :=
  argState e 249 0x3ff8000000000000#64 0x4000000000000000#64 0x3fe0000000000000#64 0

/-- The result plus one. -/
def fmaPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = fma (s.regs 1) (s.regs 2) (s.regs 3) + 1

/-- The model's `1.5 · 2 + 0.5` is `3.5`. -/
theorem fma_example :
    fma 0x3ff8000000000000#64 0x4000000000000000#64 0x3fe0000000000000#64 =
      0x400c000000000000#64 := by
  decide +kernel

theorem fma_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fma) :
    ¬ Correct p e { fmaSem with post := fmaPostPlusOne } :=
  have hp : fmaSpec.pre (fmaWitnessAt e) :=
    callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)
  Correct.refute_post (sp := fmaSpec) (fma_verified_at p e h).sat (fma_verified_at p e h).cuIndep (fmaWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmaSpec] at h
      have h1 : AgreesQNaN
          (fma 0x3ff8000000000000#64 0x4000000000000000#64 0x3fe0000000000000#64)
          (s'.regs 0) := h
      have h2 : s'.regs 0 =
          fma 0x3ff8000000000000#64 0x4000000000000000#64 0x3fe0000000000000#64 + 1 := h'
      rw [fma_example] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 249 holds: the worst feasible input runs out of 248 CUs, so the
spec's bound is exact. -/
theorem fma_not_cu248_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fma) :
    ¬ Satisfies p e { fmaSpec with cuBound := fun _ => 248 } :=
  Satisfies.refute_fault (argState e 248 0x1f625a23d31fa3df#64 0x1f606d9d380627e1#64
      0x800000012d7de3bf#64 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (fma_faults_at p e h)

end Builtins.Float
