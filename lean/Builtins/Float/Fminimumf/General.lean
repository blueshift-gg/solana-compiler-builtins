import Sbpf.VcgenTac
import Builtins.Generated.Code.Fminimumf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Float.MinMaxF
import Builtins.Witness
import Builtins.Float.Fminimumf.Spec
import Builtins.Correct

/-!
# `fminimumf`: f32 minimum, NaN propagated (`f32::minimum`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their binary32 bit patterns in the low halves of `r1` and `r2` (the high halves
may hold anything), through a `callx` (the harness calls the symbol through a black-boxed
pointer), and the result comes back in `r0`, zero-extended. LLVM emits the libcall for
Rust's `f32::minimum` (`llvm.minimum.f32`).

Contract: the low half of `r0` is `Binary32.minimum a b` (`Ieee754/Binary32/MinMax.lean`):
the lesser operand, NaN if either is NaN, with `-0 < +0`; bit for bit (one of the operands), except that where the model
gives a NaN any quiet NaN is accepted (`Binary32.AgreesQNaN`; the bytecode returns
`f32::NAN`); its high half is zero. The function is a leaf: no `call`/`callx` and no load
or store, so its footprint is empty and it needs no call-depth headroom.

The bytecode (`src/float/fminimumf.rs` with `src/float/minmaxf.rs` inlined, one `lddw`, no
loop, ending in `exit`) is the f64 `fminimum`'s with each operand register shifted
left by 32 first: a NaN test of each operand, `f32::NAN` if either is NaN (`x << 33 > 0xff00000000000000`, one constant for both), then
`pick_lt`'s signed comparisons of the shifted registers, and the lesser one's shifted
register shifted back down (`>> 32`), which zero-extends it.

Proof, in two layers:

1. `fminimumf_impl`: the bytecode computes `fminimumfImpl r1 r2`, the transcription in
   `Builtins/Float/MinMaxF.lean` (`vcgen_tac`).
2. `fminimumfImpl_agrees` (`Builtins/Float/MinMaxF.lean`): the transcription is below `2^32`
   and its low half `AgreesQNaN` with `Binary32.minimum` of the low halves, a statement
   about the reference model with no reference to the bytecode.

`fminimumf_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fminimumf_not_wrong_post` refutes the
post with the result plus one on the witness `a = +0` with the high half `0xdeadbeef`,
`b = +0` (neither NaN, equal keys: the longest path; the result is `+0`, zero-extended).
`fminimumf_cu_worst` shows that this input takes exactly 17 CUs, so `fminimumf_not_cu16`
refutes the bound 16.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fminimumf`): the layer-1 proof runs on the code alone
(`Generated.Code.fminimumf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Fminimumf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `fminimumf` is a leaf: it stays in its slots and calls nothing. -/
theorem fminimumf_leaf : Generated.Code.fminimumf.LeafOk := by leaf_ok

/-- `fminimumfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fminimumfSpec_feasible (p : Program) (e : Nat) : fminimumfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `fminimumfImpl` of its inputs. -/
def fminimumfImplSpec : Spec :=
  { fminimumfSpec with post := fun s s' => s'.regs 0 = fminimumfImpl (s.regs 1) (s.regs 2) }

/-- `fminimumf` computes `fminimumfImpl r1 r2` within 17 CUs, writing no memory. -/
theorem fminimumf_impl_local : Satisfies Generated.Code.fminimumf.prog 0 fminimumfImplSpec := by
  vcgen_tac [fminimumfImplSpec, fminimumfSpec, fminimumfImpl, pickLt, nanF, loF, minmaxf_allOnes_slt]

theorem fminimumf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimumf) :
    Satisfies p e fminimumfImplSpec :=
  fminimumf_impl_local.at_leaf fminimumf_leaf h (by pc_free)

/-- The semantics of `fminimumf`, the same for every build: `fminimumfSpec` without its bound
(`Builtins/Correct.lean`). -/
def fminimumfSem : SemSpec := fminimumfSpec.sem

/-- `fminimumf` meets `fminimumfSpec`: layer 1 (`fminimumf_impl`) and layer 2. -/
theorem fminimumf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimumf) :
    Verified p e (fminimumfSem.withBound fminimumfSpec.cuBound) :=
  show Verified p e fminimumfSpec from {
  sat := (fminimumf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      show (s'.regs 0).toNat < 2 ^ 32 ∧
        Binary32.AgreesQNaN (Binary32.minimum (f32Arg (s.regs 1)) (f32Arg (s.regs 2))) (f32Arg (s'.regs 0))
      rw [show s'.regs 0 = fminimumfImpl (s.regs 1) (s.regs 2) from h]
      exact fminimumfImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fminimumfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fminimumf` must meet `fminimumfSem`: this one does (within the harness bound). -/
theorem fminimumf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimumf) :
    Correct p e fminimumfSem :=
  (fminimumf_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = +0` (high half `0xdeadbeef`), `b = +0`: the longest path; the result is `+0`. -/
def fminimumfWitnessAt (e : Nat) : State :=
  argState e 17 0xdeadbeef00000000#64 0x0000000000000000#64 0 0

/-- On `fminimumfWitnessAt`'s inputs, the run takes exactly 17 CUs. -/
def fminimumfCuSpec : Spec :=
  { fminimumfSpec with
    pre := fun s => s.regs 1 = 0xdeadbeef00000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧ 17 ≤ s.cu
    post := fun s s' => s'.cu + 17 = s.cu }

theorem fminimumf_cu_worst_local : Satisfies Generated.Code.fminimumf.prog 0 fminimumfCuSpec := by
  vcgen_tac [fminimumfCuSpec, fminimumfSpec]

theorem fminimumf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimumf) :
    Satisfies p e fminimumfCuSpec :=
  fminimumf_cu_worst_local.at_leaf fminimumf_leaf h (by pc_free)

/-- The result plus one: the model's result, zero-extended, plus one. -/
def fminimumfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.minimum (f32Arg (s.regs 1)) (f32Arg (s.regs 2))).setWidth 64 + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fminimumf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimumf) :
    ¬ Correct p e { fminimumfSem with post := fminimumfPostPlusOne } :=
  have hp : fminimumfSpec.pre (fminimumfWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fminimumfSpec) (fminimumf_verified_at p e h).sat (fminimumf_verified_at p e h).cuIndep (fminimumfWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fminimumfSpec, fminimumfPostPlusOne] at h h'
      have e1 : (fminimumfWitnessAt e).regs 1 = 0xdeadbeef00000000#64 := rfl
      have e2 : (fminimumfWitnessAt e).regs 2 = 0x0000000000000000#64 := rfl
      have hv : Binary32.minimum (f32Arg 0xdeadbeef00000000#64) (f32Arg 0x0000000000000000#64) =
          0x00000000#32 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fminimumf_not_cu16_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimumf) :
    ¬ Satisfies p e { fminimumfSpec with cuBound := fun _ => 16 } :=
  (fminimumf_cu_worst_at p e h).refute_cu (fminimumfWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
