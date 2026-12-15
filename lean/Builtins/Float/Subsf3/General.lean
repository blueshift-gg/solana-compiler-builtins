import Sbpf.Triple
import Ieee754.Binary32.QNaN
import Builtins.Float.Entry
import Builtins.Float.Addsf3.General
import Builtins.Float.Subsf3.Worst
import Builtins.Witness
import Sbpf.VcgenTac
import Builtins.Float.Subsf3.Spec
import Builtins.Correct

/-!
# `__subsf3`: f32 subtraction (proved, for any program that holds its code and its callee's)

ABI: as `__addsf3` (`Builtins/Float/Addsf3.lean`): the f32 operands in the low halves of
`r1`, `r2` (any high halves), the result in `r0`, zero-extended.

Contract: `r0 < 2^32`, and its low half is `a - b` rounded to nearest, ties to even
(`Binary32.sub`, i.e. `a + (-b)`), bit for bit including the sign of zero (`x - x = +0`),
or a quiet NaN where the IEEE result is NaN.

`__subsf3` flips the sign of `r2`'s low half and makes a nested `call` to `__addsf3` (it is
`xor64 r2, -0x80000000; call __addsf3; exit`: the immediate is sign-extended, so the xor
also flips the high half, which `__addsf3` ignores). So it writes no memory of its own,
but its `pre` gives what the nested call needs: one more frame below the depth limit, and
an `r10` that does not wrap when the frame is pushed.

Proof: `subsf3_impl_local` runs the three instructions with `vcgen_tac` in the local program
`subsf3Q` (`Subsf3/Local.lean`: `__subsf3`'s code, then `__addsf3`'s), the nested call
summarized by `Addsf3.addsf_impl_at` there (`__addsf3` returns `addsfImpl r1 r2` within 87 CUs)
through the annotation's `calls`: the result is `addsfImpl a (b ^ 0xffffffff80000000)`,
within `2 + 87 + 1 = 90` CUs. Then `Addsf3.addsfImpl_agrees`, with the low half of
`b ^ 0xffffffff80000000` being `Binary32.neg (b's low half)` and
`sub a b = add a (neg b)` (the model's definition).

Every theorem here is about any program `p` that holds `__subsf3`'s code at a slot `e` and
`__addsf3`'s at a slot `e'`, with the call at `e + 1` reaching `e'` (`CallsTo`): the local
program's run moves there by `Satisfies.reloc` (`subsf3_link`). `Builtins/Float/Subsf3.lean`
states them for the harness at its entry.

No vacuity: `subsf3_not_wrong_post_at` refutes the post with the result plus one (on
`1.0 - 2.0`, result `0xbf800000`). The bound 90 is tight: `a = 0x01000000`,
`b = 0x00ffffff` (`-b` is `__addsf3`'s worst case), given 89 CUs, runs out before it
returns (`Subsf3.Worst.faults_at`), so `subsf3_not_cu89_at` refutes every bound below 90.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `subsf3Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem subsf3Spec_feasible (p : Program) (e : Nat) : subsf3Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (entryState_callEntry p _ _))⟩ (by decide_pc)

/-- The transcription spec of `__subsf3`: `r0 = addsfImpl r1 (r2 ^ 0xffffffff80000000)`. -/
def subsf3ImplSpec : Spec :=
  { subsf3Spec with
    post := fun s s' =>
      s'.regs 0 = Addsf3.addsfImpl (s.regs 1) (s.regs 2 ^^^ 0xffffffff80000000#64) }

/-- The nested call (slot `1`) summarized by `__addsf3`'s transcription spec, which the local
program holds after `__subsf3` (slot 3). -/
def subsf3Annot : Annot subsf3Q where
  calls j := if j = 1 then
    some ⟨Generated.Code.subsf3.len, Addsf3.addsfImplSpec,
      Addsf3.addsf_impl_at _ _ subsf3Q_addsf3⟩ else none

/-- `__subsf3` returns `addsfImpl a (b ^ 0xffffffff80000000)` within 90 CUs (the local
program). -/
theorem subsf3_impl_local : Satisfies subsf3Q 0 subsf3ImplSpec := by
  vcgen_tac (a := subsf3Annot) [subsf3ImplSpec, subsf3Spec, subsf3Annot, Generated.Code.subsf3,
    Addsf3.addsfImplSpec]

/-- `__subsf3` returns `addsfImpl a (b ^ 0xffffffff80000000)` within 90 CUs, in any program
that holds its code at `e` and `__addsf3`'s at `e'`, the call at `e + 1` reaching `e'`. -/
theorem subsf3_impl_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.subsf3)
    (hc : CallsTo p (e + 1) e') (ha : Contains p e' Generated.Code.addsf3) :
    Satisfies p e subsf3ImplSpec :=
  Satisfies.reloc (x := (⟨0, Generated.Code.subsf3.len⟩, e)) (subsf3_link h hc ha)
    (by simp [calleePieces]) (by pc_free) subsf3_impl_local

/-- The low half of `b ^ 0xffffffff80000000` is the negation of `b`'s. -/
theorem subsf3_f32_neg (b : BitVec 64) :
    f32Arg (b ^^^ 0xffffffff80000000#64) = Binary32.neg (f32Arg b) := by
  unfold f32Arg Binary32.neg
  rw [BitVec.setWidth_xor]
  rfl

/-- The semantics of `__subsf3`, the same for every build: `subsf3Spec` without its bound
(`Builtins/Correct.lean`). -/
def subsf3Sem : SemSpec := subsf3Spec.sem

/-- `__subsf3` meets `subsf3Spec`. -/
theorem subsf3_verified_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.subsf3)
    (hc : CallsTo p (e + 1) e') (ha : Contains p e' Generated.Code.addsf3) :
    Verified p e (subsf3Sem.withBound subsf3Spec.cuBound) :=
  show Verified p e subsf3Spec from {
  sat := (subsf3_impl_at p e e' h hc ha).mono (fun _ h => h)
    (fun s s' _ h => by
      show (s'.regs 0).toNat < 2 ^ 32 ∧
        Binary32.AgreesQNaN (Binary32.sub (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
      rw [show s'.regs 0 = Addsf3.addsfImpl (s.regs 1) (s.regs 2 ^^^ 0xffffffff80000000#64) from h]
      have := Addsf3.addsfImpl_agrees (s.regs 1) (s.regs 2 ^^^ 0xffffffff80000000#64)
      rw [subsf3_f32_neg] at this
      exact this)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := subsf3Spec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__subsf3` must meet `subsf3Sem`: this one does (within the harness bound). -/
theorem subsf3_correct_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.subsf3)
    (hc : CallsTo p (e + 1) e') (ha : Contains p e' Generated.Code.addsf3) :
    Correct p e subsf3Sem :=
  (subsf3_verified_at p e e' h hc ha).correct

/-! ## No vacuity -/

/-- `1.0 - 2.0` (`0x3f800000 - 0x40000000 = 0xbf800000`), at slot `e`. -/
def subsf3WitnessAt (e : Nat) : State :=
  argState e 90 0x3f800000#64 0x40000000#64 0 0

/-- The result plus one. -/
def subsf3PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.sub (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64 + 1

/-- The post with the result plus one fails on `1.0 - 2.0` (the result is not a NaN). -/
theorem subsf3_not_wrong_post_at (p : Program) (e e' : Nat)
    (h : Contains p e Generated.Code.subsf3) (hc : CallsTo p (e + 1) e')
    (ha : Contains p e' Generated.Code.addsf3) :
    ¬ Correct p e { subsf3Sem with post := subsf3PostPlusOne } :=
  have hp : subsf3Spec.pre (subsf3WitnessAt e) := ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩
  Correct.refute_post (sp := subsf3Spec) (subsf3_verified_at p e e' h hc ha).sat
    (subsf3_verified_at p e e' h hc ha).cuIndep (subsf3WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [subsf3Spec] at h
      have hv : Binary32.sub (f32Arg 0x3f800000#64) (f32Arg 0x40000000#64) = 0xbf800000#32 := by
        decide
      have h1 : Binary32.AgreesQNaN (Binary32.sub (f32Arg 0x3f800000#64) (f32Arg 0x40000000#64))
          (f32Arg (s'.regs 0)) := h.2
      have h2 : s'.regs 0 =
          (Binary32.sub (f32Arg 0x3f800000#64) (f32Arg 0x40000000#64)).setWidth 64 + 1 := h'
      rw [hv] at h1 h2
      rw [h2] at h1
      revert h1; decide

/-- No spec bound below 90 holds: the worst input runs out of 89 CUs, so the spec's bound
is tight. -/
theorem subsf3_not_cu89_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.subsf3)
    (hc : CallsTo p (e + 1) e') (ha : Contains p e' Generated.Code.addsf3) :
    ¬ Satisfies p e { subsf3Spec with cuBound := fun _ => 89 } :=
  Satisfies.refute_fault (Subsf3.Worst.witnessAt e 89) ⟨by decide_pc, by decide_pc,
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))⟩ rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (Subsf3.Worst.faults_at p e e' h hc ha)

end Builtins.Float
