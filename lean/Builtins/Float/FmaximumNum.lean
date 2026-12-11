import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.MinMax
import Builtins.NoVacuity
import Builtins.Float.FmaximumNum.Spec
import Builtins.Correct

/-!
# `fmaximum_num`: f64 maximum, NaN ignored (`f64::max`) (proved)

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
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

#guard (Generated.entry "fmaximum_num").isSome

/-- `fmaximumNumSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmaximumNumSpec_feasible : fmaximumNumSpec.Feasible Generated.program fmaximumNumEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- Layer 1: the bytecode's result is the transcription `fmaximumNumImpl` of its inputs. -/
def fmaximumNumImplSpec : Spec :=
  { fmaximumNumSpec with post := fun s s' => s'.regs 0 = fmaximumNumImpl (s.regs 1) (s.regs 2) }

/-- The slot after the function's last instruction (a `goto` back to `e + 16`): a cut point
with invariant `False`, so that the symbolic run of that `goto`'s dead fall-through stops
there instead of running into the next function. -/
def fmaximumNumAnnot : Annot Generated.program where
  cuts := [fmaximumNumEntry + 22]
  inv j := if j = fmaximumNumEntry + 22 then some (fun _ _ => False) else none
  variant j := if j = fmaximumNumEntry + 22 then some (fun _ _ => 0) else none

/-- `fmaximum_num` computes `fmaximumNumImpl r1 r2` within 15 CUs, writing no memory. -/
theorem fmaximum_num_impl : Satisfies Generated.program fmaximumNumEntry fmaximumNumImplSpec := by
  vcgen_tac (a := fmaximumNumAnnot) [fmaximumNumImplSpec, fmaximumNumSpec, fmaximumNumEntry, fmaximumNumAnnot, fmaximumNumImpl, pickLt, nanShl]

/-- The semantics of `fmaximum_num`, the same for every build: `fmaximumNumSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmaximumNumSem : SemSpec := fmaximumNumSpec.sem

/-- `fmaximum_num` meets `fmaximumNumSpec`: layer 1 (`fmaximum_num_impl`) and layer 2. -/
theorem fmaximum_num_verified : Verified Generated.program fmaximumNumEntry (fmaximumNumSem.withBound fmaximumNumSpec.cuBound) :=
  show Verified Generated.program fmaximumNumEntry fmaximumNumSpec from {
  sat := fmaximum_num_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesQNaN (maximumNumber (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = fmaximumNumImpl (s.regs 1) (s.regs 2) from h]
      exact fmaximumNumImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmaximumNumSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmaximum_num` must meet `fmaximumNumSem`: this one does (within the harness bound). -/
theorem fmaximum_num_correct : Correct Generated.program fmaximumNumEntry fmaximumNumSem :=
  fmaximum_num_verified.correct

/-! ## No vacuity -/

/-- `a = +0`, `b = -0` (`-0 <s +0` as signed patterns, `a` nonnegative: the longest path); the result is `+0`. -/
def fmaximumNumWitness : State :=
  argState fmaximumNumEntry 15 0x0000000000000000#64 0x8000000000000000#64 0 0

/-- On `fmaximumNumWitness`'s inputs, the run takes exactly 15 CUs. -/
def fmaximumNumCuSpec : Spec :=
  { fmaximumNumSpec with
    pre := fun s => s.regs 1 = 0x0000000000000000#64 ∧ s.regs 2 = 0x8000000000000000#64 ∧ 15 ≤ s.cu
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fmaximum_num_cu_worst : Satisfies Generated.program fmaximumNumEntry fmaximumNumCuSpec := by
  vcgen_tac (a := fmaximumNumAnnot) [fmaximumNumCuSpec, fmaximumNumSpec, fmaximumNumEntry, fmaximumNumAnnot]

/-- The result plus one. -/
def fmaximumNumPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = maximumNumber (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_num_not_wrong_post :
    ¬ Correct Generated.program fmaximumNumEntry { fmaximumNumSem with post := fmaximumNumPostPlusOne } :=
  have hp : fmaximumNumSpec.pre fmaximumNumWitness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := fmaximumNumSpec) fmaximum_num_verified.sat fmaximum_num_verified.cuIndep fmaximumNumWitness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmaximumNumSpec, fmaximumNumPostPlusOne] at h h'
      have e1 : fmaximumNumWitness.regs 1 = 0x0000000000000000#64 := rfl
      have e2 : fmaximumNumWitness.regs 2 = 0x8000000000000000#64 := rfl
      have hv : maximumNumber 0x0000000000000000#64 0x8000000000000000#64 = 0x0000000000000000#64 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fmaximum_num_not_cu14 :
    ¬ Satisfies Generated.program fmaximumNumEntry { fmaximumNumSpec with cuBound := fun _ => 14 } :=
  fmaximum_num_cu_worst.refute_cu fmaximumNumWitness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
