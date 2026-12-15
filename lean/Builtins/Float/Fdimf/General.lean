import Sbpf.Triple
import Ieee754.Binary32.QNaN
import Ieee754.Binary32.Fdim
import Builtins.Float.Entry
import Builtins.Float.Addsf3.General
import Builtins.Float.FdimfMath
import Builtins.Witness
import Sbpf.VcgenTac
import Builtins.Float.Fdimf.Spec
import Builtins.Float.Fdimf.Worst
import Builtins.Correct

/-!
# `fdimf`: f32 positive difference (proved, for any program that holds its code and its callee's)

ABI: as `__addsf3` (`Builtins/Float/Addsf3.lean`): the f32 operands in the low halves of
`r1`, `r2` (any high halves), the result in `r0`, zero-extended (`extern "C" fn(f32, f32)
-> u64`). The harness calls the symbol through a black-boxed pointer (`callx`). Rust's
deprecated `f32::abs_sub` calls `fdimf` in the IR (upstream `libm`'s, a weak definition,
otherwise).

Contract: `r0 < 2^32`, and its low half is `fdim a b` (`Ieee754/Binary32/Fdim.lean`):
`a - b` rounded to nearest, ties to even (`Binary32.sub`) if `a > b`, `+0` if `a ≤ b`, bit
for bit; where an operand is NaN, a quiet NaN (`Binary32.AgreesQNaN`; the bytecode returns
`f32::NAN`, `0x7fc00000`).

`fdimf` tests each operand for NaN (returning `0x7fc00000`), then compares the registers
shifted left by 32 (the `i32` order of the low halves): for `a` nonnegative signed, for
`a` negative unsigned (`b` negative too and of larger magnitude); and either returns `+0`
or calls `__addsf3` with `b`'s sign flipped (`xor64` with `0xffffffff80000000`, `call`,
`exit`, as `__subsf3` does, without `__subsf3`'s own call level). So it writes no memory
of its own, but its `pre` gives what the nested call needs (`Sbpf/Triple.lean`,
"Composition"): one more frame below the depth limit, and an `r10` that does not wrap when
the frame is pushed.

Proof, in two layers:

1. `fdimf_impl_local`: the bytecode computes `fdimfImpl r1 r2` (`Builtins/Float/FdimfMath.lean`),
   `vcgen_tac` in the local program `fdimfQ` (`Fdimf/Local.lean`: `fdimf`'s code, then
   `__addsf3`'s) with the nested call summarized by `Addsf3.addsf_impl_at` (`__addsf3` returns
   `addsfImpl a (b ^ 0xffffffff80000000)` within 87 CUs). Both paths to the call take 17
   instructions, so the bound is `17 + 87 + 1 = 105`.
2. `fdimfImpl_agrees` (`Builtins/Float/FdimfMath.lean`): the transcription's low half is
   the model's `fdim` up to quiet NaNs, and its high half is zero.

`fdimf_verified_at` combines them with `Satisfies.mono`.

Every theorem here is about any program `p` that holds `fdimf`'s code at a slot `e` and
`__addsf3`'s at a slot `e'`, with the call at `e + 20` reaching `e'` (`CallsTo`): the local
program's run moves there by `Satisfies.reloc` (`fdimf_link`). `Builtins/Float/Fdimf.lean`
states them for the harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fdimf_not_wrong_post_at` refutes the post with
the result plus one (on `fdimf(3.5, 2.0) = 1.5`). The bound 105 is tight: `a = 0x01000000`,
`b = 0x00ffffff` (`__subsf3`'s worst input), given 104 CUs, runs out before it returns
(`Fdimf.Worst.faults_at`, `Builtins/Float/Fdimf/Worst.lean`), so `fdimf_not_cu104_at` refutes
every bound below 105.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `fdimfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fdimfSpec_feasible (p : Program) (e : Nat) : fdimfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (entryState_callEntry p _ _))⟩ (by decide_pc)

/-- The transcription spec of `fdimf`: `r0 = fdimfImpl r1 r2`. -/
def fdimfImplSpec : Spec :=
  { fdimfSpec with post := fun s s' => s'.regs 0 = fdimfImpl (s.regs 1) (s.regs 2) }

/-- The nested call (slot `20`) summarized by `__addsf3`'s transcription spec, which the local
program holds after `fdimf` (slot 22). -/
def fdimfAnnot : Annot fdimfQ where
  calls j := if j = 20 then
    some ⟨Generated.Code.fdimf.len, Addsf3.addsfImplSpec,
      Addsf3.addsf_impl_at _ _ fdimfQ_addsf3⟩ else none

/-- `fdimf` returns `fdimfImpl a b` within 105 CUs (the local program). -/
theorem fdimf_impl_local : Satisfies fdimfQ 0 fdimfImplSpec := by
  vcgen_unfold (a := fdimfAnnot) [fdimfImplSpec, fdimfSpec, fdimfAnnot, Generated.Code.fdimf,
    Addsf3.addsfImplSpec, fdimfImpl, fdimfTest, fdimfNan]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals vcgen_solve

/-- `fdimf` returns `fdimfImpl a b` within 105 CUs, in any program that holds its code at `e`
and `__addsf3`'s at `e'`, the call at `e + 20` reaching `e'`. -/
theorem fdimf_impl_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdimf)
    (hc : CallsTo p (e + 20) e') (ha : Contains p e' Generated.Code.addsf3) :
    Satisfies p e fdimfImplSpec :=
  Satisfies.reloc (x := (⟨0, Generated.Code.fdimf.len⟩, e)) (fdimf_link h hc ha)
    (by simp [calleePieces]) (by pc_free) fdimf_impl_local

/-- The semantics of `fdimf`, the same for every build: `fdimfSpec` without its bound
(`Builtins/Correct.lean`). -/
def fdimfSem : SemSpec := fdimfSpec.sem

/-- `fdimf` meets `fdimfSpec`. -/
theorem fdimf_verified_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdimf)
    (hc : CallsTo p (e + 20) e') (ha : Contains p e' Generated.Code.addsf3) :
    Verified p e (fdimfSem.withBound fdimfSpec.cuBound) :=
  show Verified p e fdimfSpec from {
  sat := (fdimf_impl_at p e e' h hc ha).mono (fun _ h => h)
    (fun s s' _ h => by
      show (s'.regs 0).toNat < 2 ^ 32 ∧
        Binary32.AgreesQNaN (Binary32.fdim (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
      rw [show s'.regs 0 = fdimfImpl (s.regs 1) (s.regs 2) from h]
      exact fdimfImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fdimfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fdimf` must meet `fdimfSem`: this one does (within the harness bound). -/
theorem fdimf_correct_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdimf)
    (hc : CallsTo p (e + 20) e') (ha : Contains p e' Generated.Code.addsf3) :
    Correct p e fdimfSem :=
  (fdimf_verified_at p e e' h hc ha).correct

/-! ## No vacuity -/

/-- `fdimf(3.5, 2.0) = 1.5` (`0x40600000`, `0x40000000`, `0x3fc00000`), at slot `e`. -/
def fdimfWitnessAt (e : Nat) : State :=
  argState e 105 0x40600000#64 0x40000000#64 0 0

/-- The result plus one. -/
def fdimfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.fdim (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64 + 1

/-- The post with the result plus one fails on `fdimf(3.5, 2.0)` (the result is not a NaN). -/
theorem fdimf_not_wrong_post_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdimf)
    (hc : CallsTo p (e + 20) e') (ha : Contains p e' Generated.Code.addsf3) :
    ¬ Correct p e { fdimfSem with post := fdimfPostPlusOne } :=
  have hp : fdimfSpec.pre (fdimfWitnessAt e) := ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩
  Correct.refute_post (sp := fdimfSpec) (fdimf_verified_at p e e' h hc ha).sat
    (fdimf_verified_at p e e' h hc ha).cuIndep (fdimfWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fdimfSpec] at h
      have hv : Binary32.fdim (f32Arg 0x40600000#64) (f32Arg 0x40000000#64) = 0x3fc00000#32 := by
        decide
      have h1 : Binary32.AgreesQNaN (Binary32.fdim (f32Arg 0x40600000#64) (f32Arg 0x40000000#64))
          (f32Arg (s'.regs 0)) := h.2
      have h2 : s'.regs 0 =
          (Binary32.fdim (f32Arg 0x40600000#64) (f32Arg 0x40000000#64)).setWidth 64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 105 holds: the worst input runs out of 104 CUs, so the spec's bound
is tight. -/
theorem fdimf_not_cu104_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.fdimf)
    (hc : CallsTo p (e + 20) e') (ha : Contains p e' Generated.Code.addsf3) :
    ¬ Satisfies p e { fdimfSpec with cuBound := fun _ => 104 } :=
  Satisfies.refute_fault (Fdimf.Worst.witnessAt e 104) ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (Fdimf.Worst.faults_at p e e' h hc ha)

end Builtins.Float
