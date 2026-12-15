import Sbpf.VcgenTac
import Builtins.Generated.Code.Fmaximum
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Float.MinMax
import Builtins.Witness
import Builtins.Float.Fmaximum.Spec
import Builtins.Correct

/-!
# `fmaximum`: f64 maximum, NaN propagated (`f64::maximum`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(the harness calls the symbol through a black-boxed pointer), and the result comes back
in `r0`. LLVM emits the libcall for Rust's `f64::maximum` (`llvm.maximum`).

Contract: `r0` is `maximum a b` (`Ieee754/Binary64/MinMax.lean`): the greater operand, NaN if either is NaN, with
`-0 < +0`; bit for bit (one of the operands), except that where the model gives a NaN
any quiet NaN is accepted (`AgreesQNaN`; the bytecode returns `f64::NAN`). The function is a leaf: no `call`/`callx` and no
load or store, so its footprint is empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 20`, 19 instructions, the two `lddw` taking two slots each) is
`src/float/fmaximum.rs` with `src/float/minmax.rs` inlined: the NaN test of each operand
(`x << 1 > 0xffe0000000000000`, one constant for both; `f64::NAN` for a NaN result),
then `pick_lt`'s signed comparisons of the bit patterns. It has no loop.

Proof, in two layers:

1. `fmaximum_impl`: the bytecode computes `fmaximumImpl r1 r2`, the transcription in
   `Builtins/Float/MinMax.lean` (`vcgen_tac`).
2. `fmaximumImpl_agrees` (`Builtins/Float/MinMax.lean`): `AgreesQNaN (maximum a b) (fmaximumImpl a b)`,
   a statement about the reference model with no reference to the bytecode.

`fmaximum_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fmaximum_not_wrong_post` refutes the
post with the result plus one (`a = b = +0` (neither NaN, `a ≤s b` and `b` nonnegative: the longest path); the result is `+0`). `fmaximum_cu_worst` shows that this input takes exactly 15 CUs
(the longest path), so `fmaximum_not_cu14` refutes the bound 14.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fmaximum`): the layer-1 proof runs on the code alone
(`Generated.Code.fmaximum.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Fmaximum.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `fmaximum` is a leaf: it stays in its slots and calls nothing. -/
theorem fmaximum_leaf : Generated.Code.fmaximum.LeafOk := by leaf_ok

/-- `fmaximumSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmaximumSpec_feasible (p : Program) (e : Nat) : fmaximumSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `fmaximumImpl` of its inputs. -/
def fmaximumImplSpec : Spec :=
  { fmaximumSpec with post := fun s s' => s'.regs 0 = fmaximumImpl (s.regs 1) (s.regs 2) }

/-- `fmaximum` computes `fmaximumImpl r1 r2` within 15 CUs, writing no memory. -/
theorem fmaximum_impl_local : Satisfies Generated.Code.fmaximum.prog 0 fmaximumImplSpec := by
  vcgen_tac [fmaximumImplSpec, fmaximumSpec, fmaximumImpl, pickLt, nanShl]

theorem fmaximum_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum) :
    Satisfies p e fmaximumImplSpec :=
  fmaximum_impl_local.at_leaf fmaximum_leaf h (by pc_free)

/-- The semantics of `fmaximum`, the same for every build: `fmaximumSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmaximumSem : SemSpec := fmaximumSpec.sem

/-- `fmaximum` meets `fmaximumSpec`: layer 1 (`fmaximum_impl`) and layer 2. -/
theorem fmaximum_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum) :
    Verified p e (fmaximumSem.withBound fmaximumSpec.cuBound) :=
  show Verified p e fmaximumSpec from {
  sat := (fmaximum_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesQNaN (maximum (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = fmaximumImpl (s.regs 1) (s.regs 2) from h]
      exact fmaximumImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmaximumSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmaximum` must meet `fmaximumSem`: this one does (within the harness bound). -/
theorem fmaximum_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum) :
    Correct p e fmaximumSem :=
  (fmaximum_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = +0` (neither NaN, `a ≤s b` and `b` nonnegative: the longest path); the result is `+0`. -/
def fmaximumWitnessAt (e : Nat) : State :=
  argState e 15 0x0000000000000000#64 0x0000000000000000#64 0 0

/-- On `fmaximumWitnessAt`'s inputs, the run takes exactly 15 CUs. -/
def fmaximumCuSpec : Spec :=
  { fmaximumSpec with
    pre := fun s => s.regs 1 = 0x0000000000000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧ 15 ≤ s.cu
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fmaximum_cu_worst_local : Satisfies Generated.Code.fmaximum.prog 0 fmaximumCuSpec := by
  vcgen_tac [fmaximumCuSpec, fmaximumSpec]

theorem fmaximum_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum) :
    Satisfies p e fmaximumCuSpec :=
  fmaximum_cu_worst_local.at_leaf fmaximum_leaf h (by pc_free)

/-- The result plus one. -/
def fmaximumPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = maximum (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum) :
    ¬ Correct p e { fmaximumSem with post := fmaximumPostPlusOne } :=
  have hp : fmaximumSpec.pre (fmaximumWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fmaximumSpec) (fmaximum_verified_at p e h).sat (fmaximum_verified_at p e h).cuIndep (fmaximumWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmaximumSpec, fmaximumPostPlusOne] at h h'
      have e1 : (fmaximumWitnessAt e).regs 1 = 0x0000000000000000#64 := rfl
      have e2 : (fmaximumWitnessAt e).regs 2 = 0x0000000000000000#64 := rfl
      have hv : maximum 0x0000000000000000#64 0x0000000000000000#64 = 0x0000000000000000#64 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fmaximum_not_cu14_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fmaximum) :
    ¬ Satisfies p e { fmaximumSpec with cuBound := fun _ => 14 } :=
  (fmaximum_cu_worst_at p e h).refute_cu (fmaximumWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
