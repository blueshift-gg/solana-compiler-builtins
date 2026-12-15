import Sbpf.Triple
import Ieee754.Binary32
import Ieee754.Binary32.QNaN
import Builtins.Float.Entry
import Builtins.Float.Mulsf3.Layer1
import Builtins.Float.Mulsf3.Math
import Builtins.Witness
import Builtins.Float.Mulsf3.Spec
import Builtins.Correct

/-!
# `__mulsf3`: f32 multiplication (proved, for any program that holds its code)

ABI: the `f32` operands in the low halves of `r1` and `r2` (the high halves may hold
anything), the result's bits in `r0`, zero-extended: LLVM's callers take a softened `float`
libcall result as `zeroext` (an `f32` Rust return type would leave the high half undefined,
so `src/float/mulsf3.rs` returns `u64`).

Contract: the low half of `r0` is `a · b` rounded to nearest, ties to even
(`Binary32.mul`), bit for bit, the sign of a zero result included (overflow to `±∞`,
gradual underflow); where the IEEE result is NaN (a NaN operand, `∞ · 0`), any quiet NaN
(`Binary32.AgreesQNaN`; the bytecode returns `f32::NAN`, `0x7fc00000`, whatever the
operands' payloads); the high half is zero.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (`src/float/mulsf3.rs`): two normal operands (the hot path, 39 CUs to a normal
result) multiply their 24-bit significands in one 64-bit `mul`; the product, in
`[2^46, 2^48)`, is normalized to `[2^47, 2^48)` by one conditional bit, rounded off 24 bits
by adding `2^23 - 1` and the kept lsb, and added to the sign and the exponent field (a
rounding carry rolls into the exponent, up to `∞`). A result below the normal range shifts
the product right first, keeping a sticky bit. A subnormal operand is normalized first by a
binary search (16, 8, 4, 2, 1).

Proof, in two layers:

1. `mulsf3_impl_at` (`Builtins/Float/Mulsf3/Layer1.lean`): the bytecode computes
   `mulsf3Impl r1 r2` (`Builtins/Float/Mulsf3/Impl.lean`) within 89 CUs.
2. `mulsf3Impl_agrees` (`Builtins/Float/Mulsf3/Math.lean`): the transcription is zero-extended
   and agrees with `Binary32.mul`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.mulsf3`): the proofs run on the code alone (`Code.mulsf3.prog`, from slot
0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Mulsf3.lean`
states them for the harness at its entry.

No vacuity: `mulsf3_not_wrong_post_at` refutes the post with the result plus one on
`1.5 · 2`; `mulsf3_faults_local` runs `1.5 · 2^-149` (a normal operand times the smallest
subnormal: four steps of the binary search, then a subnormal result, a tie whose
shifted-out bits are zero; 89 CUs) in the kernel with 88 CUs, so `mulsf3_not_cu88_at` refutes
every bound below 89.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `mulsf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem mulsf3Spec_feasible (p : Program) (e : Nat) : mulsf3Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `__mulsf3`, the same for every build: `mulsf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def mulsf3Sem : SemSpec := mulsf3Spec.sem

/-- `__mulsf3` meets `mulsf3Spec`: layer 1 (`mulsf3_impl_at`) and layer 2 (`mulsf3Impl_agrees`). -/
theorem mulsf3_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.mulsf3) :
    Verified p e (mulsf3Sem.withBound mulsf3Spec.cuBound) :=
  show Verified p e mulsf3Spec from {
  sat := (mulsf3_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [mulsf3ImplSpec] at h
      simp only [mulsf3Spec]
      rw [h]
      exact mulsf3Impl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := mulsf3Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__mulsf3` must meet `mulsf3Sem`: this one does (within the harness bound). -/
theorem mulsf3_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.mulsf3) :
    Correct p e mulsf3Sem :=
  (mulsf3_verified_at p e h).correct

/-! ## No vacuity -/

/-- `1.5 · 2 = 3` in f32 (`0x3fc00000 · 0x40000000 = 0x40400000`), at slot `e`. -/
def mulsf3WitnessAt (e : Nat) : State :=
  argState e 89 0x3fc00000#64 0x40000000#64 0 0

/-- The result plus one. -/
def mulsf3PostPlusOne (s s' : State) : Prop :=
  f32Arg (s'.regs 0) = Binary32.mul (f32Arg (s.regs 1)) (f32Arg (s.regs 2)) + 1

/-- The model's `1.5 · 2` is `3`: the transcription gives `3`, which is not a NaN. -/
theorem mulsf3_three :
    Binary32.mul (f32Arg 0x3fc00000#64) (f32Arg 0x40000000#64) = 0x40400000#32 := by
  have h := (mulsf3Impl_agrees 0x3fc00000#64 0x40000000#64).2
  have hi : f32Arg (mulsf3Impl 0x3fc00000#64 0x40000000#64) = 0x40400000#32 := by decide
  rw [hi] at h
  unfold Binary32.AgreesQNaN at h
  split at h
  · revert h; decide
  · exact h.symm

theorem mulsf3_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.mulsf3) :
    ¬ Correct p e { mulsf3Sem with post := mulsf3PostPlusOne } :=
  have hp : mulsf3Spec.pre (mulsf3WitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := mulsf3Spec) (mulsf3_verified_at p e h).sat
    (mulsf3_verified_at p e h).cuIndep (mulsf3WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [mulsf3Spec] at h
      have h1 : Binary32.AgreesQNaN (Binary32.mul (f32Arg 0x3fc00000#64) (f32Arg 0x40000000#64))
          (f32Arg (s'.regs 0)) := h.2
      have h2 : f32Arg (s'.regs 0) =
          Binary32.mul (f32Arg 0x3fc00000#64) (f32Arg 0x40000000#64) + 1 := h'
      rw [mulsf3_three] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- With 88 CUs the worst input `1.5 · 2^-149` runs out before it returns (the code alone,
from slot 0). -/
theorem mulsf3_faults_local :
    (runRet Generated.Code.mulsf3.prog 300 (argState 0 88 0x3fc00000#64 0x1#64 0 0)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 88 CUs the worst input `1.5 · 2^-149` runs out before it returns, wherever a program
holds the code. -/
theorem mulsf3_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.mulsf3) :
    (runRet p 300 (argState e 88 0x3fc00000#64 0x1#64 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 88 0x3fc00000#64 0x1#64 0 0) mulsf3_leaf h rfl
    (argState_frames _ _ _ _ _ _) rfl mulsf3_faults_local trivial

/-- No spec bound below 89 holds: the worst feasible input runs out of 88 CUs, so the
spec's bound is exact. -/
theorem mulsf3_not_cu88_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.mulsf3) :
    ¬ Satisfies p e { mulsf3Spec with cuBound := fun _ => 88 } :=
  Satisfies.refute_fault (argState e 88 0x3fc00000#64 0x1#64 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (mulsf3_faults_at p e h)

end Builtins.Float
