import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.MinMax
import Builtins.NoVacuity
import Builtins.Float.Fmaximum.Spec
import Builtins.Correct

/-!
# `fmaximum`: f64 maximum, NaN propagated (`f64::maximum`) (proved)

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
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

#guard (Generated.entry "fmaximum").isSome

/-- `fmaximumSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fmaximumSpec_feasible : fmaximumSpec.Feasible Generated.program fmaximumEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- Layer 1: the bytecode's result is the transcription `fmaximumImpl` of its inputs. -/
def fmaximumImplSpec : Spec :=
  { fmaximumSpec with post := fun s s' => s'.regs 0 = fmaximumImpl (s.regs 1) (s.regs 2) }

/-- `fmaximum` computes `fmaximumImpl r1 r2` within 15 CUs, writing no memory. -/
theorem fmaximum_impl : Satisfies Generated.program fmaximumEntry fmaximumImplSpec := by
  vcgen_tac [fmaximumImplSpec, fmaximumSpec, fmaximumEntry, fmaximumImpl, pickLt, nanShl]

/-- The semantics of `fmaximum`, the same for every build: `fmaximumSpec` without its bound
(`Builtins/Correct.lean`). -/
def fmaximumSem : SemSpec := fmaximumSpec.sem

/-- `fmaximum` meets `fmaximumSpec`: layer 1 (`fmaximum_impl`) and layer 2. -/
theorem fmaximum_verified : Verified Generated.program fmaximumEntry (fmaximumSem.withBound fmaximumSpec.cuBound) :=
  show Verified Generated.program fmaximumEntry fmaximumSpec from {
  sat := fmaximum_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      show AgreesQNaN (maximum (s.regs 1) (s.regs 2)) (s'.regs 0)
      rw [show s'.regs 0 = fmaximumImpl (s.regs 1) (s.regs 2) from h]
      exact fmaximumImpl_agrees _ _)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fmaximumSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `fmaximum` must meet `fmaximumSem`: this one does (within the harness bound). -/
theorem fmaximum_correct : Correct Generated.program fmaximumEntry fmaximumSem :=
  fmaximum_verified.correct

/-! ## No vacuity -/

/-- `a = b = +0` (neither NaN, `a ≤s b` and `b` nonnegative: the longest path); the result is `+0`. -/
def fmaximumWitness : State :=
  argState fmaximumEntry 15 0x0000000000000000#64 0x0000000000000000#64 0 0

/-- On `fmaximumWitness`'s inputs, the run takes exactly 15 CUs. -/
def fmaximumCuSpec : Spec :=
  { fmaximumSpec with
    pre := fun s => s.regs 1 = 0x0000000000000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧ 15 ≤ s.cu
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fmaximum_cu_worst : Satisfies Generated.program fmaximumEntry fmaximumCuSpec := by
  vcgen_tac [fmaximumCuSpec, fmaximumSpec, fmaximumEntry]

/-- The result plus one. -/
def fmaximumPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = maximum (s.regs 1) (s.regs 2) + 1

/-- The post with the result plus one fails on the witness (its result is not a NaN). -/
theorem fmaximum_not_wrong_post :
    ¬ Correct Generated.program fmaximumEntry { fmaximumSem with post := fmaximumPostPlusOne } :=
  have hp : fmaximumSpec.pre fmaximumWitness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := fmaximumSpec) fmaximum_verified.sat fmaximum_verified.cuIndep fmaximumWitness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      dsimp only [fmaximumSpec, fmaximumPostPlusOne] at h h'
      have e1 : fmaximumWitness.regs 1 = 0x0000000000000000#64 := rfl
      have e2 : fmaximumWitness.regs 2 = 0x0000000000000000#64 := rfl
      have hv : maximum 0x0000000000000000#64 0x0000000000000000#64 = 0x0000000000000000#64 := by decide +kernel
      rw [e1, e2, hv] at h h'
      rw [h'] at h
      revert h; decide

theorem fmaximum_not_cu14 :
    ¬ Satisfies Generated.program fmaximumEntry { fmaximumSpec with cuBound := fun _ => 14 } :=
  fmaximum_cu_worst.refute_cu fmaximumWitness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
