import Sbpf.VcgenTac
import Builtins.Generated.Code.FminimumNum
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Float.MinMax
import Builtins.Witness
import Builtins.Float.FminimumNum.Spec
import Builtins.Correct

/-!
# `fminimum_num`: f64 minimum, NaN ignored (`f64::min`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(the harness calls the symbol through a black-boxed pointer), and the result comes back
in `r0`. LLVM emits the libcall for Rust's `f64::min` (`llvm.minimumnum`).

Contract: `r0` is `minimumNumber a b` (`Ieee754/Binary64/MinMax.lean`): the lesser operand, a NaN operand ignored unless both are NaN, with
`-0 < +0`; bit for bit (one of the operands), except that where the model gives a NaN
any quiet NaN is accepted (`AgreesQNaN`; the bytecode returns `f64::NAN`). The function is a leaf: no `call`/`callx` and no
load or store, so its footprint is empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 21`, 20 instructions, the two `lddw` taking two slots each;
its last instruction a `goto`, so `e + 22` is a cut point with invariant `False`) is
`src/float/fminimum_num.rs` with `src/float/minmax.rs` inlined: the NaN test of each operand
(`x << 1 > 0xffe0000000000000`, one constant for both; `f64::NAN` for a NaN result),
then `pick_lt`'s signed comparisons of the bit patterns. It has no loop.

Proof, in two layers:

1. `fminimum_num_impl`: the bytecode computes `fminimumNumImpl r1 r2`, the transcription in
   `Builtins/Float/MinMax.lean` (`vcgen_tac`).
2. `fminimumNumImpl_agrees` (`Builtins/Float/MinMax.lean`): `AgreesQNaN (minimumNumber a b) (fminimumNumImpl a b)`,
   a statement about the reference model with no reference to the bytecode.

`fminimum_num_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fminimum_num_not_wrong_post` refutes the
post with the result plus one (`a = -0`, `b = +0` (`-0 <s +0` as signed patterns, `b` nonnegative: the longest path); the result is `-0`). `fminimum_num_cu_worst` shows that this input takes exactly 15 CUs
(the longest path), so `fminimum_num_not_cu14` refutes the bound 14.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fminimum_num`): the layer-1 proof runs on the code alone
(`Generated.Code.fminimum_num.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/FminimumNum.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `fminimum_num` is a leaf: it stays in its slots and calls nothing. -/
theorem fminimum_num_leaf : Generated.Code.fminimum_num.LeafOk := by leaf_ok

/-- `fminimumNumSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fminimumNumSpec_feasible (p : Program) (e : Nat) : fminimumNumSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `fminimumNumImpl` of its inputs. -/
def fminimumNumImplSpec : Spec :=
  { fminimumNumSpec with post := fun s s' => s'.regs 0 = fminimumNumImpl (s.regs 1) (s.regs 2) }

/-- The slot after the function's last instruction (a `goto` back to `e + 16`): a cut point
with invariant `False`, so that the symbolic run of that `goto`'s dead fall-through stops
there instead of running into the next function. -/
def fminimumNumAnnot : Annot Generated.Code.fminimum_num.prog where
  cuts := [22]
  inv j := if j = 22 then some (fun _ _ => False) else none
  variant j := if j = 22 then some (fun _ _ => 0) else none

/-- `fminimum_num` computes `fminimumNumImpl r1 r2` within 15 CUs, writing no memory. -/
theorem fminimum_num_impl_local : Satisfies Generated.Code.fminimum_num.prog 0 fminimumNumImplSpec := by
  vcgen_tac (a := fminimumNumAnnot) [fminimumNumImplSpec, fminimumNumSpec, fminimumNumAnnot, fminimumNumImpl, pickLt, nanShl]

theorem fminimum_num_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum_num) :
    Satisfies p e fminimumNumImplSpec :=
  fminimum_num_impl_local.at_leaf fminimum_num_leaf h (by pc_free)

/-- The semantics of `fminimum_num`, the same for every build: `fminimumNumSpec` without its bound
(`Builtins/Correct.lean`). -/
def fminimumNumSem : SemSpec := fminimumNumSpec.sem

/-- `fminimum_num` meets `fminimumNumSpec`: layer 1 (`fminimum_num_impl`) and layer 2. -/
theorem fminimum_num_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum_num) :
    Verified p e (fminimumNumSem.withBound fminimumNumSpec.cuBound) :=
  show Verified p e fminimumNumSpec from {
  sat := (fminimum_num_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesQNaN (minimumNumber (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = fminimumNumImpl (s.regs 1) (s.regs 2) from h]
      exact fminimumNumImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fminimumNumSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fminimum_num` must meet `fminimumNumSem`: this one does (within the harness bound). -/
theorem fminimum_num_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum_num) :
    Correct p e fminimumNumSem :=
  (fminimum_num_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = -0`, `b = +0` (`-0 <s +0` as signed patterns, `b` nonnegative: the longest path); the result is `-0`. -/
def fminimumNumWitnessAt (e : Nat) : State :=
  argState e 15 0x8000000000000000#64 0x0000000000000000#64 0 0

/-- On `fminimumNumWitnessAt`'s inputs, the run takes exactly 15 CUs. -/
def fminimumNumCuSpec : Spec :=
  { fminimumNumSpec with
    pre := fun s => s.regs 1 = 0x8000000000000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧ 15 ≤ s.cu
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fminimum_num_cu_worst_local : Satisfies Generated.Code.fminimum_num.prog 0 fminimumNumCuSpec := by
  vcgen_tac (a := fminimumNumAnnot) [fminimumNumCuSpec, fminimumNumSpec, fminimumNumAnnot]

theorem fminimum_num_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum_num) :
    Satisfies p e fminimumNumCuSpec :=
  fminimum_num_cu_worst_local.at_leaf fminimum_num_leaf h (by pc_free)

/-- The result plus one. -/
def fminimumNumPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = minimumNumber (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fminimum_num_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum_num) :
    ¬ Correct p e { fminimumNumSem with post := fminimumNumPostPlusOne } :=
  have hp : fminimumNumSpec.pre (fminimumNumWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fminimumNumSpec) (fminimum_num_verified_at p e h).sat (fminimum_num_verified_at p e h).cuIndep (fminimumNumWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fminimumNumSpec, fminimumNumPostPlusOne] at h h'
      have e1 : (fminimumNumWitnessAt e).regs 1 = 0x8000000000000000#64 := rfl
      have e2 : (fminimumNumWitnessAt e).regs 2 = 0x0000000000000000#64 := rfl
      have hv : minimumNumber 0x8000000000000000#64 0x0000000000000000#64 = 0x8000000000000000#64 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fminimum_num_not_cu14_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum_num) :
    ¬ Satisfies p e { fminimumNumSpec with cuBound := fun _ => 14 } :=
  (fminimum_num_cu_worst_at p e h).refute_cu (fminimumNumWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
