import Sbpf.VcgenTac
import Builtins.Generated.Code.FmaximumNumf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Float.MinMaxF
import Builtins.Witness
import Builtins.Float.FmaximumNumf.Spec
import Builtins.Correct

/-!
# `fmaximum_numf`: f32 maximum, NaN ignored (`f32::max`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their binary32 bit patterns in the low halves of `r1` and `r2` (the high halves
may hold anything), through a `callx` (the harness calls the symbol through a black-boxed
pointer), and the result comes back in `r0`, zero-extended. LLVM emits the libcall for
Rust's `f32::max` (`llvm.maximumnum.f32`).

Contract: the low half of `r0` is `Binary32.maximumNumber a b` (`Ieee754/Binary32/MinMax.lean`):
the greater operand, a NaN operand ignored unless both are NaN, with `-0 < +0`; bit for bit (one of the operands), except that where the model
gives a NaN any quiet NaN is accepted (`Binary32.AgreesQNaN`; the bytecode returns
`f32::NAN`); its high half is zero. The function is a leaf: no `call`/`callx` and no load
or store, so its footprint is empty and it needs no call-depth headroom.

The bytecode (`src/float/fmaximum_numf.rs` with `src/float/minmaxf.rs` inlined, one `lddw`, no
loop, ending in `exit`) is the f64 `fmaximum_num`'s with each operand register shifted
left by 32 first: a NaN test of each operand, `f32::NAN` only when both are NaN (`x << 33 > 0xff00000000000000`, one constant for both), then
`pick_lt`'s signed comparisons of the shifted registers, and the greater one's shifted
register shifted back down (`>> 32`), which zero-extends it.

Proof, in two layers:

1. `fmaximum_numf_impl`: the bytecode computes `fmaximumNumfImpl r1 r2`, the transcription in
   `Builtins/Float/MinMaxF.lean` (`vcgen_tac`).
2. `fmaximumNumfImpl_agrees` (`Builtins/Float/MinMaxF.lean`): the transcription is below `2^32`
   and its low half `AgreesQNaN` with `Binary32.maximumNumber` of the low halves, a statement
   about the reference model with no reference to the bytecode.

`fmaximum_numf_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fmaximum_numf_not_wrong_post` refutes the
post with the result plus one on the witness `a = +0` with the high half `0xdeadbeef`,
`b = +0` (neither NaN, equal keys: the longest path; the result is `+0`, zero-extended).
`fmaximum_numf_cu_worst` shows that this input takes exactly 17 CUs, so `fmaximum_numf_not_cu16`
refutes the bound 16.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fmaximum_numf`): the layer-1 proof runs on the code alone
(`Generated.Code.fmaximum_numf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/FmaximumNumf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `fmaximum_numf` is a leaf: it stays in its slots and calls nothing. -/
theorem fmaximum_numf_leaf : Generated.Code.fmaximum_numf.LeafOk := by leaf_ok

/-- `fmaximumNumfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmaximumNumfSpec_feasible (p : Program) (e : Nat) : fmaximumNumfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `fmaximumNumfImpl` of its inputs. -/
def fmaximumNumfImplSpec : Spec :=
  { fmaximumNumfSpec with post := fun s s' => s'.regs 0 = fmaximumNumfImpl (s.regs 1) (s.regs 2) }

/-- `fmaximum_numf` computes `fmaximumNumfImpl r1 r2` within 17 CUs, writing no memory. -/
theorem fmaximum_numf_impl_local : Satisfies Generated.Code.fmaximum_numf.prog 0 fmaximumNumfImplSpec := by
  vcgen_tac [fmaximumNumfImplSpec, fmaximumNumfSpec, fmaximumNumfImpl, pickLt, nanF, loF, minmaxf_allOnes_slt]

theorem fmaximum_numf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_numf) :
    Satisfies p e fmaximumNumfImplSpec :=
  fmaximum_numf_impl_local.at_leaf fmaximum_numf_leaf h (by pc_free)

/-- The semantics of `fmaximum_numf`, the same for every build: `fmaximumNumfSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmaximumNumfSem : SemSpec := fmaximumNumfSpec.sem

/-- `fmaximum_numf` meets `fmaximumNumfSpec`: layer 1 (`fmaximum_numf_impl`) and layer 2. -/
theorem fmaximum_numf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_numf) :
    Verified p e (fmaximumNumfSem.withBound fmaximumNumfSpec.cuBound) :=
  show Verified p e fmaximumNumfSpec from {
  sat := (fmaximum_numf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      show (s'.regs 0).toNat < 2 ^ 32 ∧
        Binary32.AgreesQNaN (Binary32.maximumNumber (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
      rw [show s'.regs 0 = fmaximumNumfImpl (s.regs 1) (s.regs 2) from h]
      exact fmaximumNumfImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmaximumNumfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmaximum_numf` must meet `fmaximumNumfSem`: this one does (within the harness bound). -/
theorem fmaximum_numf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_numf) :
    Correct p e fmaximumNumfSem :=
  (fmaximum_numf_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = +0` (high half `0xdeadbeef`), `b = +0`: the longest path; the result is `+0`. -/
def fmaximumNumfWitnessAt (e : Nat) : State :=
  argState e 17 0xdeadbeef00000000#64 0x0000000000000000#64 0 0

/-- On `fmaximumNumfWitnessAt`'s inputs, the run takes exactly 17 CUs. -/
def fmaximumNumfCuSpec : Spec :=
  { fmaximumNumfSpec with
    pre := fun s => s.regs 1 = 0xdeadbeef00000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧ 17 ≤ s.cu
    post := fun s s' => s'.cu + 17 = s.cu }

theorem fmaximum_numf_cu_worst_local : Satisfies Generated.Code.fmaximum_numf.prog 0 fmaximumNumfCuSpec := by
  vcgen_tac [fmaximumNumfCuSpec, fmaximumNumfSpec]

theorem fmaximum_numf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_numf) :
    Satisfies p e fmaximumNumfCuSpec :=
  fmaximum_numf_cu_worst_local.at_leaf fmaximum_numf_leaf h (by pc_free)

/-- The result plus one: the model's result, zero-extended, plus one. -/
def fmaximumNumfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.maximumNumber (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64 + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_numf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_numf) :
    ¬ Correct p e { fmaximumNumfSem with post := fmaximumNumfPostPlusOne } :=
  have hp : fmaximumNumfSpec.pre (fmaximumNumfWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fmaximumNumfSpec) (fmaximum_numf_verified_at p e h).sat (fmaximum_numf_verified_at p e h).cuIndep (fmaximumNumfWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmaximumNumfSpec, fmaximumNumfPostPlusOne] at h h'
      have e1 : (fmaximumNumfWitnessAt e).regs 1 = 0xdeadbeef00000000#64 := rfl
      have e2 : (fmaximumNumfWitnessAt e).regs 2 = 0x0000000000000000#64 := rfl
      have hv : Binary32.maximumNumber (f32Arg 0xdeadbeef00000000#64) (f32Arg 0x0000000000000000#64) =
          0x00000000#32 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fmaximum_numf_not_cu16_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum_numf) :
    ¬ Satisfies p e { fmaximumNumfSpec with cuBound := fun _ => 16 } :=
  (fmaximum_numf_cu_worst_at p e h).refute_cu (fmaximumNumfWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
