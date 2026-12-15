import Sbpf.Triple
import Ieee754.Binary32.Fma
import Builtins.Float.Entry
import Builtins.Float.Fmaf.Layer1
import Builtins.Float.Fmaf.Math
import Builtins.Witness
import Builtins.Float.Fmaf.Spec
import Builtins.Float.Fmaf.Worst
import Builtins.Correct

/-!
# `fmaf`: f32 fused multiply-add (proved, for any program that holds its code)

ABI: the `f32`s `x`, `y`, `z` in the low halves of `r1`, `r2`, `r3` (the high halves may hold
anything), the result's bits in `r0`, zero-extended: LLVM's callers take a softened `float`
libcall result as `zeroext` (an `f32` Rust return type would leave the high half undefined,
so `src/float/fmaf.rs` returns `u64`, as `sqrtf` does).

Contract: the low half of `r0` is IEEE 754-2019 `fusedMultiplyAdd` (`Binary32.fma`,
`Ieee754/Binary32/Fma.lean`): `x · y + z` computed exactly and rounded once to nearest, ties
to even, with overflow to `±∞`, gradual underflow and the signed zeros of an exact zero sum
(`+0`, or `-0` for two negative zero terms); a quiet NaN (the bytecode returns `0x7fc00000`)
for a NaN operand, `∞ · 0` (even with a NaN `z`) and `∞ - ∞`
(`Binary32.AgreesQNaN`); the high half is zero.

The function spills `|x|`, `|y|`, `|z|` to its own frame on the special-operand path, so its
`pre` is `FrameOk`, which every call entry meets; it makes no call.

The bytecode (`src/float/fmaf.rs`): the product's significand `m_x · m_y` (exact, 48 bits)
and `z`'s are placed at `p = m_x·m_y·2^13` and `q = m_z·2^37` (subnormal operands unpacked
to their fraction at exponent 1, without normalizing), the one whose last bit has the smaller
exponent shifted right by the difference with the bits shifted out ORed into its last bit,
the two added or subtracted, the sum normalized to `[2^61, 2^62)` by a binary search, and
rounded once (38 bits for a normal result, more for a subnormal one).

Proof, in two layers:

1. `fmaf_impl_at` (`Builtins/Float/Fmaf/Layer1.lean`): the bytecode computes `fmafImpl r1 r2 r3`
   (`Builtins/Float/Fmaf/Impl.lean`) within 165 CUs, cut at the joins
   (`Builtins/Float/Fmaf/Annot.lean`); the variants are the longest paths, since the longest
   path through the function is feasible.
2. `fmafImpl_agrees` (`Builtins/Float/Fmaf/Math.lean`): the transcription is below `2^32` and
   agrees with `Binary32.fma`. The sticky bit is exact (`fmaf_jam_round`,
   `Builtins/Float/Fmaf/Jam.lean`): bits are lost only past the trailing zeros of `p` or `q`,
   and then the sum is at least `2^25` or its last bit lies below `2^-151`, two places below
   every rounding point, where the sum, odd, rounds as the exact value
   (`fmaf_rx_sandwich`, `Builtins/Float/Fmaf/Round.lean`).

No vacuity: `fmaf_not_wrong_post` refutes the post with the result plus one on
`1.5 · 2 + 0.5 = 3.5`; `fmaf_faults_local` (`Builtins/Float/Fmaf/Worst.lean`) runs `x = 2^-126`, `y = 2^-100`, `z = -0` (a product
so far below `z`'s exponent that it is the sticky bit alone: every step of the normalization
and the subnormal rounding, 165 CUs) in the kernel with 164 CUs, so `fmaf_not_cu164` refutes
every bound below 165.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fmaf`): the proofs run on the code alone (`Generated.Code.fmaf.prog`,
from slot 0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Fmaf.lean`
states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754 Builtins.Float.Fmaf

/-- `fmafSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmafSpec_feasible (p : Program) (e : Nat) : fmafSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _))
    (by decide_pc)

/-- The semantics of `fmaf`, the same for every build: `fmafSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmafSem : SemSpec := fmafSpec.sem

/-- `fmaf` meets `fmafSpec`: layer 1 (`fmaf_impl_at`) and layer 2 (`fmafImpl_agrees`). -/
theorem fmaf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaf) :
    Verified p e (fmafSem.withBound fmafSpec.cuBound) :=
  show Verified p e fmafSpec from {
  sat := (fmaf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fmafImplSpec] at h
      simp only [fmafSpec]
      rw [h]
      exact fmafImpl_agrees _ _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmafSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmaf` must meet `fmafSem`: this one does (within the harness bound). -/
theorem fmaf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaf) :
    Correct p e fmafSem :=
  (fmaf_verified_at p e h).correct

/-! ## No vacuity -/

/-- `1.5 · 2 + 0.5 = 3.5` in f32 (`0x3fc00000`, `0x40000000`, `0x3f000000 ↦ 0x40600000`). -/
def fmafWitnessAt (e : Nat) : State :=
  argState e 165 0x3fc00000#64 0x40000000#64 0x3f000000#64 0

/-- The result plus one. -/
def fmafPostPlusOne (s s' : State) : Prop :=
  f32Arg (s'.regs 0) = Binary32.fma (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) (f32Arg (s.regs 3)) + 1

/-- The model's `1.5 · 2 + 0.5` is `3.5`: the transcription gives `3.5`, which is not a NaN. -/
theorem fmaf_example :
    Binary32.fma (f32Arg 0x3fc00000#64) (f32Arg 0x40000000#64) (f32Arg 0x3f000000#64) =
      0x40600000#32 := by
  have h := (fmafImpl_agrees 0x3fc00000#64 0x40000000#64 0x3f000000#64).2
  have hi : f32Arg (fmafImpl 0x3fc00000#64 0x40000000#64 0x3f000000#64) = 0x40600000#32 := by
    decide
  rw [hi] at h
  unfold Binary32.AgreesQNaN at h
  split at h
  · revert h; decide
  · exact h.symm

theorem fmaf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaf) :
    ¬ Correct p e { fmafSem with post := fmafPostPlusOne } :=
  have hp : fmafSpec.pre (fmafWitnessAt e) :=
    callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)
  Correct.refute_post (sp := fmafSpec) (fmaf_verified_at p e h).sat (fmaf_verified_at p e h).cuIndep (fmafWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmafSpec] at h
      have h1 : Binary32.AgreesQNaN
          (Binary32.fma (f32Arg 0x3fc00000#64) (f32Arg 0x40000000#64) (f32Arg 0x3f000000#64))
          (f32Arg (s'.regs 0)) := h.2
      have h2 : f32Arg (s'.regs 0) =
          Binary32.fma (f32Arg 0x3fc00000#64) (f32Arg 0x40000000#64) (f32Arg 0x3f000000#64) + 1 := h'
      rw [fmaf_example] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 165 holds: the worst feasible input runs out of 164 CUs, so the
spec's bound is exact. -/
theorem fmaf_not_cu164_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaf) :
    ¬ Satisfies p e { fmafSpec with cuBound := fun _ => 164 } :=
  Satisfies.refute_fault (argState e 164 0x00800000#64 0x0d800000#64 0x80000000#64 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (fmaf_faults_at p e h)

end Builtins.Float
