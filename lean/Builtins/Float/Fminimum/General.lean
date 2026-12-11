import Sbpf.VcgenTac
import Builtins.Generated.Code.Fminimum
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Float.MinMax
import Builtins.Witness
import Builtins.Float.Fminimum.Spec
import Builtins.Correct

/-!
# `fminimum`: f64 minimum, NaN propagated (`f64::minimum`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(the harness calls the symbol through a black-boxed pointer), and the result comes back
in `r0`. LLVM emits the libcall for Rust's `f64::minimum` (`llvm.minimum`).

Contract: `r0` is `minimum a b` (`Ieee754/Binary64/MinMax.lean`): the lesser operand, NaN if either is NaN, with
`-0 < +0`; bit for bit (one of the operands), except that where the model gives a NaN
any quiet NaN is accepted (`AgreesQNaN`; the bytecode returns `f64::NAN`). The function is a leaf: no `call`/`callx` and no
load or store, so its footprint is empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 20`, 19 instructions, the two `lddw` taking two slots each) is
`src/float/fminimum.rs` with `src/float/minmax.rs` inlined: the NaN test of each operand
(`x << 1 > 0xffe0000000000000`, one constant for both; `f64::NAN` for a NaN result),
then `pick_lt`'s signed comparisons of the bit patterns. It has no loop.

Proof, in two layers:

1. `fminimum_impl`: the bytecode computes `fminimumImpl r1 r2`, the transcription in
   `Builtins/Float/MinMax.lean` (`vcgen_tac`).
2. `fminimumImpl_agrees` (`Builtins/Float/MinMax.lean`): `AgreesQNaN (minimum a b) (fminimumImpl a b)`,
   a statement about the reference model with no reference to the bytecode.

`fminimum_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fminimum_not_wrong_post` refutes the
post with the result plus one (`a = b = +0` (neither NaN, `b ≤s a` and `a` nonnegative: the longest path); the result is `+0`). `fminimum_cu_worst` shows that this input takes exactly 15 CUs
(the longest path), so `fminimum_not_cu14` refutes the bound 14.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fminimum`): the layer-1 proof runs on the code alone
(`Generated.Code.fminimum.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Fminimum.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `fminimum` is a leaf: it stays in its slots and calls nothing. -/
theorem fminimum_leaf : Generated.Code.fminimum.LeafOk := by leaf_ok

/-- `fminimumSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fminimumSpec_feasible (p : Program) (e : Nat) : fminimumSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `fminimumImpl` of its inputs. -/
def fminimumImplSpec : Spec :=
  { fminimumSpec with post := fun s s' => s'.regs 0 = fminimumImpl (s.regs 1) (s.regs 2) }

/-- `fminimum` computes `fminimumImpl r1 r2` within 15 CUs, writing no memory. -/
theorem fminimum_impl_local : Satisfies Generated.Code.fminimum.prog 0 fminimumImplSpec := by
  vcgen_tac [fminimumImplSpec, fminimumSpec, fminimumImpl, pickLt, nanShl]

theorem fminimum_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum) :
    Satisfies p e fminimumImplSpec :=
  fminimum_impl_local.at_leaf fminimum_leaf h (by pc_free)

/-- The semantics of `fminimum`, the same for every build: `fminimumSpec` without its bound
(`Builtins/Correct.lean`). -/
def fminimumSem : SemSpec := fminimumSpec.sem

/-- `fminimum` meets `fminimumSpec`: layer 1 (`fminimum_impl`) and layer 2. -/
theorem fminimum_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum) :
    Verified p e (fminimumSem.withBound fminimumSpec.cuBound) :=
  show Verified p e fminimumSpec from {
  sat := (fminimum_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesQNaN (minimum (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = fminimumImpl (s.regs 1) (s.regs 2) from h]
      exact fminimumImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fminimumSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `fminimum` must meet `fminimumSem`: this one does (within the harness bound). -/
theorem fminimum_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum) :
    Correct p e fminimumSem :=
  (fminimum_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = +0` (neither NaN, `b ≤s a` and `a` nonnegative: the longest path); the result is `+0`. -/
def fminimumWitnessAt (e : Nat) : State :=
  argState e 15 0x0000000000000000#64 0x0000000000000000#64 0 0

/-- On `fminimumWitnessAt`'s inputs, the run takes exactly 15 CUs. -/
def fminimumCuSpec : Spec :=
  { fminimumSpec with
    pre := fun s => s.regs 1 = 0x0000000000000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧ 15 ≤ s.cu
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fminimum_cu_worst_local : Satisfies Generated.Code.fminimum.prog 0 fminimumCuSpec := by
  vcgen_tac [fminimumCuSpec, fminimumSpec]

theorem fminimum_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum) :
    Satisfies p e fminimumCuSpec :=
  fminimum_cu_worst_local.at_leaf fminimum_leaf h (by pc_free)

/-- The result plus one. -/
def fminimumPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = minimum (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fminimum_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum) :
    ¬ Correct p e { fminimumSem with post := fminimumPostPlusOne } :=
  have hp : fminimumSpec.pre (fminimumWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fminimumSpec) (fminimum_verified_at p e h).sat (fminimum_verified_at p e h).cuIndep (fminimumWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fminimumSpec, fminimumPostPlusOne] at h h'
      have e1 : (fminimumWitnessAt e).regs 1 = 0x0000000000000000#64 := rfl
      have e2 : (fminimumWitnessAt e).regs 2 = 0x0000000000000000#64 := rfl
      have hv : minimum 0x0000000000000000#64 0x0000000000000000#64 = 0x0000000000000000#64 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fminimum_not_cu14_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fminimum) :
    ¬ Satisfies p e { fminimumSpec with cuBound := fun _ => 14 } :=
  (fminimum_cu_worst_at p e h).refute_cu (fminimumWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
