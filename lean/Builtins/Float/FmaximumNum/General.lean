import Sbpf.VcgenTac
import Builtins.Generated.Code.FmaximumNum
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Float.MinMax
import Builtins.Witness
import Builtins.Float.FmaximumNum.Spec
import Builtins.Correct

/-!
# `fmaximum_num`: f64 maximum, NaN ignored (`f64::max`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(the harness calls the symbol through a black-boxed pointer), and the result comes back
in `r0`. LLVM emits the libcall for Rust's `f64::max` (`llvm.maximumnum`).

Contract: `r0` is `maximumNumber a b` (`Ieee754/Binary64/MinMax.lean`): the greater operand, a NaN operand ignored unless both are NaN, with
`-0 < +0`; bit for bit (one of the operands), except that where the model gives a NaN
any quiet NaN is accepted (`AgreesQNaN`; the bytecode returns `f64::NAN`). The function is a leaf: no `call`/`callx` and no
load or store, so its footprint is empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 21`, 20 instructions, the two `lddw` taking two slots each;
its last instruction a `goto`, so `e + 22` is a cut point with invariant `False`) is
`src/float/fmaximum_num.rs` with `src/float/minmax.rs` inlined: the NaN test of each operand
(`x << 1 > 0xffe0000000000000`, one constant for both; `f64::NAN` for a NaN result),
then `pick_lt`'s signed comparisons of the bit patterns. It has no loop.

Proof, in two layers:

1. `fmaximum_num_impl`: the bytecode computes `fmaximumNumImpl r1 r2`, the transcription in
   `Builtins/Float/MinMax.lean` (`vcgen_tac`).
2. `fmaximumNumImpl_agrees` (`Builtins/Float/MinMax.lean`): `AgreesQNaN (maximumNumber a b) (fmaximumNumImpl a b)`,
   a statement about the reference model with no reference to the bytecode.

`fmaximum_num_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fmaximum_num_not_wrong_post` refutes the
post with the result plus one (`a = +0`, `b = -0` (`-0 <s +0` as signed patterns, `a` nonnegative: the longest path); the result is `+0`). `fmaximum_num_cu_worst` shows that this input takes exactly 15 CUs
(the longest path), so `fmaximum_num_not_cu14` refutes the bound 14.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fmaximum_num`): the layer-1 proof runs on the code alone
(`Generated.Code.fmaximum_num.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/FmaximumNum.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `fmaximum_num` is a leaf: it stays in its slots and calls nothing. -/
theorem fmaximum_num_leaf : Generated.Code.fmaximum_num.LeafOk := by leaf_ok

/-- `fmaximumNumSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmaximumNumSpec_feasible (p : Program) (e : Nat) : fmaximumNumSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `fmaximumNumImpl` of its inputs. -/
def fmaximumNumImplSpec : Spec :=
  { fmaximumNumSpec with post := fun s s' => s'.regs 0 = fmaximumNumImpl (s.regs 1) (s.regs 2) }

/-- The slot after the function's last instruction (a `goto` back to `e + 16`): a cut point
with invariant `False`, so that the symbolic run of that `goto`'s dead fall-through stops
there instead of running into the next function. -/
def fmaximumNumAnnot : Annot Generated.Code.fmaximum_num.prog where
  cuts := [22]
  inv j := if j = 22 then some (fun _ _ => False) else none
  variant j := if j = 22 then some (fun _ _ => 0) else none

/-- `fmaximum_num` computes `fmaximumNumImpl r1 r2` within 15 CUs, writing no memory. -/
theorem fmaximum_num_impl_local : Satisfies Generated.Code.fmaximum_num.prog 0 fmaximumNumImplSpec := by
  vcgen_tac (a := fmaximumNumAnnot) [fmaximumNumImplSpec, fmaximumNumSpec, fmaximumNumAnnot, fmaximumNumImpl, pickLt, nanShl]

theorem fmaximum_num_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_num) :
    Satisfies p e fmaximumNumImplSpec :=
  fmaximum_num_impl_local.at_leaf fmaximum_num_leaf h (by pc_free)

/-- The semantics of `fmaximum_num`, the same for every build: `fmaximumNumSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmaximumNumSem : SemSpec := fmaximumNumSpec.sem

/-- `fmaximum_num` meets `fmaximumNumSpec`: layer 1 (`fmaximum_num_impl`) and layer 2. -/
theorem fmaximum_num_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_num) :
    Verified p e (fmaximumNumSem.withBound fmaximumNumSpec.cuBound) :=
  show Verified p e fmaximumNumSpec from {
  sat := (fmaximum_num_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesQNaN (maximumNumber (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = fmaximumNumImpl (s.regs 1) (s.regs 2) from h]
      exact fmaximumNumImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmaximumNumSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmaximum_num` must meet `fmaximumNumSem`: this one does (within the harness bound). -/
theorem fmaximum_num_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_num) :
    Correct p e fmaximumNumSem :=
  (fmaximum_num_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = +0`, `b = -0` (`-0 <s +0` as signed patterns, `a` nonnegative: the longest path); the result is `+0`. -/
def fmaximumNumWitnessAt (e : Nat) : State :=
  argState e 15 0x0000000000000000#64 0x8000000000000000#64 0 0

/-- On `fmaximumNumWitnessAt`'s inputs, the run takes exactly 15 CUs. -/
def fmaximumNumCuSpec : Spec :=
  { fmaximumNumSpec with
    pre := fun s => s.regs 1 = 0x0000000000000000#64 ∧ s.regs 2 = 0x8000000000000000#64 ∧ 15 ≤ s.cu
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fmaximum_num_cu_worst_local : Satisfies Generated.Code.fmaximum_num.prog 0 fmaximumNumCuSpec := by
  vcgen_tac (a := fmaximumNumAnnot) [fmaximumNumCuSpec, fmaximumNumSpec, fmaximumNumAnnot]

theorem fmaximum_num_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_num) :
    Satisfies p e fmaximumNumCuSpec :=
  fmaximum_num_cu_worst_local.at_leaf fmaximum_num_leaf h (by pc_free)

/-- The result plus one. -/
def fmaximumNumPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = maximumNumber (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_num_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_num) :
    ¬ Correct p e { fmaximumNumSem with post := fmaximumNumPostPlusOne } :=
  have hp : fmaximumNumSpec.pre (fmaximumNumWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fmaximumNumSpec) (fmaximum_num_verified_at p e h).sat (fmaximum_num_verified_at p e h).cuIndep (fmaximumNumWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmaximumNumSpec, fmaximumNumPostPlusOne] at h h'
      have e1 : (fmaximumNumWitnessAt e).regs 1 = 0x0000000000000000#64 := rfl
      have e2 : (fmaximumNumWitnessAt e).regs 2 = 0x8000000000000000#64 := rfl
      have hv : maximumNumber 0x0000000000000000#64 0x8000000000000000#64 = 0x0000000000000000#64 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fmaximum_num_not_cu14_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_num) :
    ¬ Satisfies p e { fmaximumNumSpec with cuBound := fun _ => 14 } :=
  (fmaximum_num_cu_worst_at p e h).refute_cu (fmaximumNumWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
