import Sbpf.VcgenTac
import Builtins.Generated.Code.Fmaximumf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Float.MinMaxF
import Builtins.Witness
import Builtins.Float.Fmaximumf.Spec
import Builtins.Correct

/-!
# `fmaximumf`: f32 maximum, NaN propagated (`f32::maximum`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their binary32 bit patterns in the low halves of `r1` and `r2` (the high halves
may hold anything), through a `callx` (the harness calls the symbol through a black-boxed
pointer), and the result comes back in `r0`, zero-extended. LLVM emits the libcall for
Rust's `f32::maximum` (`llvm.maximum.f32`).

Contract: the low half of `r0` is `Binary32.maximum a b` (`Ieee754/Binary32/MinMax.lean`):
the greater operand, NaN if either is NaN, with `-0 < +0`; bit for bit (one of the operands), except that where the model
gives a NaN any quiet NaN is accepted (`Binary32.AgreesQNaN`; the bytecode returns
`f32::NAN`); its high half is zero. The function is a leaf: no `call`/`callx` and no load
or store, so its footprint is empty and it needs no call-depth headroom.

The bytecode (`src/float/fmaximumf.rs` with `src/float/minmaxf.rs` inlined, one `lddw`, no
loop, ending in `exit`) is the f64 `fmaximum`'s with each operand register shifted
left by 32 first: a NaN test of each operand, `f32::NAN` if either is NaN (`x << 33 > 0xff00000000000000`, one constant for both), then
`pick_lt`'s signed comparisons of the shifted registers, and the greater one's shifted
register shifted back down (`>> 32`), which zero-extends it.

Proof, in two layers:

1. `fmaximumf_impl`: the bytecode computes `fmaximumfImpl r1 r2`, the transcription in
   `Builtins/Float/MinMaxF.lean` (`vcgen_tac`).
2. `fmaximumfImpl_agrees` (`Builtins/Float/MinMaxF.lean`): the transcription is below `2^32`
   and its low half `AgreesQNaN` with `Binary32.maximum` of the low halves, a statement
   about the reference model with no reference to the bytecode.

`fmaximumf_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fmaximumf_not_wrong_post` refutes the
post with the result plus one on the witness `a = +0` with the high half `0xdeadbeef`,
`b = +0` (neither NaN, equal keys: the longest path; the result is `+0`, zero-extended).
`fmaximumf_cu_worst` shows that this input takes exactly 17 CUs, so `fmaximumf_not_cu16`
refutes the bound 16.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fmaximumf`): the layer-1 proof runs on the code alone
(`Generated.Code.fmaximumf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Fmaximumf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `fmaximumf` is a leaf: it stays in its slots and calls nothing. -/
theorem fmaximumf_leaf : Generated.Code.fmaximumf.LeafOk := by leaf_ok

/-- `fmaximumfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmaximumfSpec_feasible (p : Program) (e : Nat) : fmaximumfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `fmaximumfImpl` of its inputs. -/
def fmaximumfImplSpec : Spec :=
  { fmaximumfSpec with post := fun s s' => s'.regs 0 = fmaximumfImpl (s.regs 1) (s.regs 2) }

/-- `fmaximumf` computes `fmaximumfImpl r1 r2` within 17 CUs, writing no memory. -/
theorem fmaximumf_impl_local : Satisfies Generated.Code.fmaximumf.prog 0 fmaximumfImplSpec := by
  vcgen_tac [fmaximumfImplSpec, fmaximumfSpec, fmaximumfImpl, pickLt, nanF, loF, minmaxf_allOnes_slt]

theorem fmaximumf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximumf) :
    Satisfies p e fmaximumfImplSpec :=
  fmaximumf_impl_local.at_leaf fmaximumf_leaf h (by pc_free)

/-- The semantics of `fmaximumf`, the same for every build: `fmaximumfSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmaximumfSem : SemSpec := fmaximumfSpec.sem

/-- `fmaximumf` meets `fmaximumfSpec`: layer 1 (`fmaximumf_impl`) and layer 2. -/
theorem fmaximumf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximumf) :
    Verified p e (fmaximumfSem.withBound fmaximumfSpec.cuBound) :=
  show Verified p e fmaximumfSpec from {
  sat := (fmaximumf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      show (s'.regs 0).toNat < 2 ^ 32 ∧
        Binary32.AgreesQNaN (Binary32.maximum (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
      rw [show s'.regs 0 = fmaximumfImpl (s.regs 1) (s.regs 2) from h]
      exact fmaximumfImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmaximumfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmaximumf` must meet `fmaximumfSem`: this one does (within the harness bound). -/
theorem fmaximumf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximumf) :
    Correct p e fmaximumfSem :=
  (fmaximumf_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = +0` (high half `0xdeadbeef`), `b = +0`: the longest path; the result is `+0`. -/
def fmaximumfWitnessAt (e : Nat) : State :=
  argState e 17 0xdeadbeef00000000#64 0x0000000000000000#64 0 0

/-- On `fmaximumfWitnessAt`'s inputs, the run takes exactly 17 CUs. -/
def fmaximumfCuSpec : Spec :=
  { fmaximumfSpec with
    pre := fun s => s.regs 1 = 0xdeadbeef00000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧ 17 ≤ s.cu
    post := fun s s' => s'.cu + 17 = s.cu }

theorem fmaximumf_cu_worst_local : Satisfies Generated.Code.fmaximumf.prog 0 fmaximumfCuSpec := by
  vcgen_tac [fmaximumfCuSpec, fmaximumfSpec]

theorem fmaximumf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximumf) :
    Satisfies p e fmaximumfCuSpec :=
  fmaximumf_cu_worst_local.at_leaf fmaximumf_leaf h (by pc_free)

/-- The result plus one: the model's result, zero-extended, plus one. -/
def fmaximumfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.maximum (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64 + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximumf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximumf) :
    ¬ Correct p e { fmaximumfSem with post := fmaximumfPostPlusOne } :=
  have hp : fmaximumfSpec.pre (fmaximumfWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fmaximumfSpec) (fmaximumf_verified_at p e h).sat (fmaximumf_verified_at p e h).cuIndep (fmaximumfWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmaximumfSpec, fmaximumfPostPlusOne] at h h'
      have e1 : (fmaximumfWitnessAt e).regs 1 = 0xdeadbeef00000000#64 := rfl
      have e2 : (fmaximumfWitnessAt e).regs 2 = 0x0000000000000000#64 := rfl
      have hv : Binary32.maximum (f32Arg 0xdeadbeef00000000#64) (f32Arg 0x0000000000000000#64) =
          0x00000000#32 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fmaximumf_not_cu16_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximumf) :
    ¬ Satisfies p e { fmaximumfSpec with cuBound := fun _ => 16 } :=
  (fmaximumf_cu_worst_at p e h).refute_cu (fmaximumfWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
