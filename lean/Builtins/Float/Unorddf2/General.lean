import Sbpf.VcgenTac
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.CmpLe
import Builtins.Witness
import Builtins.Generated.Code.Unorddf2
import Builtins.Contains
import Builtins.Float.Unorddf2.Spec
import Builtins.Correct

/-!
# `__unorddf2`: f64 NaN test, `a` or `b` is NaN (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(slot 2928), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `unordResult` (`Builtins/Float/CmpSpec.lean`): `1` if
either operand is NaN (`Binary64.unord`), else `0`. LLVM lowers `is_nan` (and the NaN
arm of `clamp` and of float-to-signed-int `as`) to `__unorddf2(a, b) != 0` on all 64
bits; the spec states `≠ 0` iff `unord a b` for both the `i64` and the `i32` reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 13`, `e` the slot from which a program holds `Builtins.Generated.Code.unorddf2`, 12 instructions, the two
`lddw` taking two slots each) is `unord_f64` of `src/float/cmp.rs`: each operand's bits
below the sign are compared with `0x7ff0000000000000`, as `1`/`0` without a branch per
operand, and the two are or-ed (`unordBits`). It has no loop; the ordered inputs run
every instruction.

Proof, in two layers:

1. `unorddf2_impl`: the bytecode computes `unordBits (r1) (r2)`, the transcription of the
   Rust source in `Builtins/Float/CmpLe.lean` (`vcgen_tac`).
2. `CmpLe.lean`: `unordBits_eq_unordResult`, `unordResult_ne`, `lo32_unordResult_ne`, pure statements about the reference model, with no reference
   to the bytecode.

`unorddf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `unorddf2_not_wrong_post` refutes the
post with the result plus one (`a = b = +0`: ordered, so every instruction runs; the result is `0`).
`unorddf2_cu_worst` shows that this input takes exactly 12 CUs (the longest path), so
`unorddf2_not_cu11` refutes the bound 11.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.unorddf2`): the layer-1 proofs run on the code alone
(`Generated.Code.unorddf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Unorddf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__unorddf2` is a leaf: it stays in its slots and calls nothing. -/
theorem unorddf2_leaf : Generated.Code.unorddf2.LeafOk := by leaf_ok

/-- `unorddf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem unorddf2Spec_feasible (p : Program) (e : Nat) : unorddf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `unordBits` of its inputs. -/
def unorddf2ImplSpec : Spec :=
  { unorddf2Spec with post := fun s s' => s'.regs 0 = unordBits (s.regs 1) (s.regs 2) }

/-- `__unorddf2` computes `unordBits r1 r2` within 12 CUs, writing no memory. -/
theorem unorddf2_impl_local : Satisfies Generated.Code.unorddf2.prog 0 unorddf2ImplSpec := by
  vcgen_tac [unorddf2ImplSpec, unorddf2Spec, unordBits]

/-- `unorddf2_impl_local`, wherever a program holds the code. -/
theorem unorddf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.unorddf2) : Satisfies p e unorddf2ImplSpec :=
  unorddf2_impl_local.at_leaf unorddf2_leaf h (by pc_free)

/-- The semantics of `__unorddf2`, the same for every build: `unorddf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def unorddf2Sem : SemSpec := unorddf2Spec.sem

/-- `__unorddf2` meets `unorddf2Spec`: layer 1 (`unorddf2_impl`) and layer 2. -/
theorem unorddf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.unorddf2) : Verified p e (unorddf2Sem.withBound unorddf2Spec.cuBound) :=
  show Verified p e unorddf2Spec from {
  sat := (unorddf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [unorddf2ImplSpec] at h
      simp only [unorddf2Spec]
      rw [h, unordBits_eq_unordResult]
      exact ⟨rfl, unordResult_ne _ _, lo32_unordResult_ne _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (unorddf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__unorddf2` must meet `unorddf2Sem`: this one does (within the harness bound). -/
theorem unorddf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.unorddf2) : Correct p e unorddf2Sem :=
  (unorddf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = +0`: ordered, so every instruction runs; the result is `0`. -/
def unorddf2WitnessAt (e : Nat) : State :=
  argState e 12 0x0000000000000000#64 0x0000000000000000#64 0 0

/-- On `unorddf2WitnessAt`'s inputs, the run takes exactly 12 CUs. -/
def unorddf2CuSpec : Spec :=
  { unorddf2Spec with
    pre := fun s => s.regs 1 = 0x0000000000000000#64 ∧ s.regs 2 = 0x0000000000000000#64 ∧
      12 ≤ s.cu
    post := fun s s' => s'.cu + 12 = s.cu }

theorem unorddf2_cu_worst_local : Satisfies Generated.Code.unorddf2.prog 0 unorddf2CuSpec := by
  vcgen_tac [unorddf2CuSpec, unorddf2Spec]

/-- `unorddf2_cu_worst_local`, wherever a program holds the code. -/
theorem unorddf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.unorddf2) : Satisfies p e unorddf2CuSpec :=
  unorddf2_cu_worst_local.at_leaf unorddf2_leaf h (by pc_free)

/-- The result plus one. -/
def unorddf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = unordBits (s.regs 1) (s.regs 2) + 1

theorem unorddf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.unorddf2) :
    ¬ Correct p e { unorddf2Sem with post := unorddf2PostPlusOne } :=
  have hp : unorddf2Sem.pre (unorddf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := unorddf2Sem) (unorddf2_impl_at p e h) (fun _ _ => rfl) (unorddf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [unorddf2ImplSpec, unorddf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem unorddf2_not_cu11_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.unorddf2) :
    ¬ Satisfies p e { unorddf2Spec with cuBound := fun _ => 11 } :=
  (unorddf2_cu_worst_at p e h).refute_cu (unorddf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
