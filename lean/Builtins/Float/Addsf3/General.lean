import Sbpf.Triple
import Ieee754.Binary32.QNaN
import Builtins.Float.Entry
import Builtins.Float.Addsf3.Layer1
import Builtins.Float.Addsf3.Math
import Builtins.Float.Addsf3.Worst
import Builtins.Witness
import Builtins.Float.Addsf3.Spec
import Builtins.Correct

/-!
# `__addsf3`: f32 addition (proved, for any program that holds its code)

ABI: `a` and `b` are passed as f32 bit patterns in the low halves of `r1` and `r2` (the
high halves may hold anything: callers zero-extend, a softened `float` libcall argument
being `zeroext`, but the spec does not rely on it), and the result comes back in `r0`,
zero-extended (`extern "C" fn(f32, f32) -> u64`: LLVM's callers take a softened `float`
libcall result as `zeroext` and use the register unmasked).

Contract: `r0 < 2^32`, and its low half is `a + b` rounded to nearest, ties to even
(`Binary32.add`), bit for bit including the sign of zero (`x + -x = +0`, `-0 + -0 = -0`),
or a quiet NaN where the IEEE result is NaN (`Binary32.AgreesQNaN`). The bytecode's NaN is
the NaN operand of larger magnitude with its sign cleared and the quiet bit set (a
signaling NaN is quietened, its payload kept), or `0x7fc00000` for `∞ - ∞`.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

Proof, in two layers:

1. `Addsf3.addsf_impl_at` (`Builtins/Float/Addsf3/Layer1.lean`, the annotation in
   `Addsf3/Annot.lean`): the bytecode returns `addsfImpl (r1) (r2)`, the transcription of
   `src/float/addsf3.rs` in `Addsf3/Impl.lean`, within 87 CUs (the longest path; constant
   variants).
2. `Addsf3.addsfImpl_agrees` (`Addsf3/Math.lean`): the transcription is the model's sum. The
   operands are ordered by magnitude (the model's sum is commutative). The special
   operands are bit-pattern facts. Below `2^24` in magnitude both operands are their
   patterns times `2^-149`, and the code's integer arithmetic on the patterns is exact
   (`Addsf3/Linear.lean`). Otherwise (`Addsf3/Main.lean`) `x` is normal, `y`'s significand
   `my` is aligned by `d = ex - ey`: from `d = 26` `y` cannot move `x` (`addsf_far`);
   below, `z = mx·2^38 ± my·2^(38 - d)` is the exact sum scaled by `2^(38 - d)` (64 bits
   hold it), which the model rounds as `roundExact s z (ex - 188)`
   (`addsf_roundExact_mul_pow`). From `2^60` (`Addsf3/Hot.lean`) the two-step normalization
   and the rounding of `__floatundisf` (`n64S2`, `finP`) compute it, with overflow to `±∞`;
   below `2^60` (`Addsf3/Cold.lean`) the operands cancel (`d ≤ 1`, a difference below half
   of `x`: exact, Sterbenz), a five-step normalization finds the leading bit, and the
   result is packed exactly, or shifted exactly into a subnormal (both operands are
   multiples of `2^-149`).

`addsf3_verified_at` combines them with `Satisfies.mono`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.addsf3`): the proofs run on the code alone (`Code.addsf3.prog`, from slot
0) and move to `p` (`Satisfies.at_leaf`, `runRet_at_leaf`). `Builtins/Float/Addsf3.lean`
states them for the harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `addsf3_not_wrong_post_at` refutes the post
with the result plus one (on `1.0 + 2.0`, result `0x40400000`). The bound 87 is **tight**:
`Addsf3.Worst.faults_at` runs `a = 0x01000000`, `b = 0x80ffffff` (a cancellation to `2^37`,
every normalization step shifting, a subnormal result `0x00000001`) in the kernel: given
86 CUs it runs out, so `addsf3_not_cu86_at` refutes every bound below 87.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `addsf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem addsf3Spec_feasible (p : Program) (e : Nat) : addsf3Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `__addsf3`, the same for every build: `addsf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def addsf3Sem : SemSpec := addsf3Spec.sem

/-- `__addsf3` meets `addsf3Spec`. -/
theorem addsf3_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.addsf3) :
    Verified p e (addsf3Sem.withBound addsf3Spec.cuBound) :=
  show Verified p e addsf3Spec from {
  sat := (Addsf3.addsf_impl_at p e h).mono (fun _ _ => trivial)
    (fun s s' _ h => by
      show (s'.regs 0).toNat < 2 ^ 32 ∧
        Binary32.AgreesQNaN (Binary32.add (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
      rw [show s'.regs 0 = Addsf3.addsfImpl (s.regs 1) (s.regs 2) from h]
      exact Addsf3.addsfImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := addsf3Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__addsf3` must meet `addsf3Sem`: this one does (within the harness bound). -/
theorem addsf3_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.addsf3) :
    Correct p e addsf3Sem :=
  (addsf3_verified_at p e h).correct

/-! ## No vacuity -/

/-- `1.0 + 2.0` (`0x3f800000 + 0x40000000 = 0x40400000`), at slot `e`. -/
def addsf3WitnessAt (e : Nat) : State :=
  argState e 87 0x3f800000#64 0x40000000#64 0 0

/-- The result plus one. -/
def addsf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.add (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64 + 1

/-- The post with the result plus one fails on `1.0 + 2.0` (the result is not a NaN). -/
theorem addsf3_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.addsf3) :
    ¬ Correct p e { addsf3Sem with post := addsf3PostPlusOne } :=
  have hp : addsf3Spec.pre (addsf3WitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := addsf3Spec) (addsf3_verified_at p e h).sat
    (addsf3_verified_at p e h).cuIndep (addsf3WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [addsf3Spec] at h
      have hv : Binary32.add (f32Arg 0x3f800000#64) (f32Arg 0x40000000#64) = 0x40400000#32 := by
        decide
      have h1 : Binary32.AgreesQNaN (Binary32.add (f32Arg 0x3f800000#64) (f32Arg 0x40000000#64))
          (f32Arg (s'.regs 0)) := h.2
      have h2 : s'.regs 0 =
          (Binary32.add (f32Arg 0x3f800000#64) (f32Arg 0x40000000#64)).setWidth 64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 87 holds: the worst input runs out of 86 CUs, so the spec's bound
is tight. -/
theorem addsf3_not_cu86_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.addsf3) :
    ¬ Satisfies p e { addsf3Spec with cuBound := fun _ => 86 } :=
  Satisfies.refute_fault (Addsf3.Worst.witnessAt e 86)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl (argState_frames _ _ _ _ _ _)
    (Nat.le_refl _) (Addsf3.Worst.faults_at p e h)

end Builtins.Float
