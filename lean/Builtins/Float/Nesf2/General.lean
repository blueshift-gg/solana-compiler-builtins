import Sbpf.VcgenTac
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.CmpSf
import Builtins.Witness
import Builtins.Generated.Code.Nesf2
import Builtins.Contains
import Builtins.Float.Nesf2.Spec
import Builtins.Correct

/-!
# `__nesf2`: f32 comparison, `a ≠ b` (proved, for any program that holds its code)

ABI: an f32 argument travels in a 64-bit register, its bits in the low half. LLVM's callers
zero-extend it (`r1 <<= 32; r1 >>= 32` before the call, or an `ldxw`), but the spec assumes
nothing about the high half, and the bytecode reads only the low half (the masks with
`0x7fffffff` and the shifts left by 32). `a` is in `r1`, `b` in `r2`; the harness calls
the symbol through a `callx` with the payload's registers as they are (high halves set in
some scenarios), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `leResultSf` (`Builtins/Float/CmpSfSpec.lean`) of the low halves: `-1`, `0`, `1` (as a 64-bit value, sign-extended) for `a < b`, `a = b` (`-0 = +0`), `a > b`, and `1` if either operand is NaN. The spec states `≠ 0` iff `Binary32.eq a b` is false for both the `i64` and the `i32` reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (26 instructions, `__lesf2`, `__ltsf2`, `__eqsf2` and `__nesf2`
byte-identical) is `cmp_f32_le` of `src/float/cmpsf.rs`, `__gesf2`'s algorithm with `1`
for unordered.

Proof, in two layers:

1. `nesf2_impl`: the bytecode computes `cmpSfLe (r1) (r2)`, the transcription of the Rust
   source in `Builtins/Float/CmpSf.lean` (`vcgen_tac`).
2. `CmpSf.lean`: `cmpSfLe_eq_leResultSf`, `leResultSf_ne`, `lo32_leResultSf_ne`, pure statements about the reference model, with no reference
   to the bytecode.

`nesf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `nesf2_not_wrong_post` refutes the post with
the result plus one (`a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`). `nesf2_cu_worst` shows that this input takes exactly 22
CUs (the longest path), so `nesf2_not_cu21` refutes the bound 21.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.nesf2`): the layer-1 proofs run on the code alone
(`Generated.Code.nesf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Nesf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `__nesf2` is a leaf: it stays in its slots and calls nothing. -/
theorem nesf2_leaf : Generated.Code.nesf2.LeafOk := by leaf_ok

/-- `nesf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem nesf2Spec_feasible (p : Program) (e : Nat) : nesf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `cmpSfLe` of its inputs. -/
def nesf2ImplSpec : Spec :=
  { nesf2Spec with post := fun s s' => s'.regs 0 = cmpSfLe (s.regs 1) (s.regs 2) }

/-- `__nesf2` computes `cmpSfLe r1 r2` within 22 CUs, writing no memory. -/
theorem nesf2_impl_local : Satisfies Generated.Code.nesf2.prog 0 nesf2ImplSpec := by
  vcgen_tac [nesf2ImplSpec, nesf2Spec, cmpSfLe]

/-- `nesf2_impl_local`, wherever a program holds the code. -/
theorem nesf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nesf2) : Satisfies p e nesf2ImplSpec :=
  nesf2_impl_local.at_leaf nesf2_leaf h (by pc_free)

/-- The semantics of `__nesf2`, the same for every build: `nesf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def nesf2Sem : SemSpec := nesf2Spec.sem

/-- `__nesf2` meets `nesf2Spec`: layer 1 (`nesf2_impl`) and layer 2. -/
theorem nesf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nesf2) : Verified p e (nesf2Sem.withBound nesf2Spec.cuBound) :=
  show Verified p e nesf2Spec from {
  sat := (nesf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [nesf2ImplSpec] at h
      simp only [nesf2Spec]
      rw [h, cmpSfLe_eq_leResultSf]
      exact ⟨rfl, leResultSf_ne _ _, lo32_leResultSf_ne _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (nesf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__nesf2` must meet `nesf2Sem`: this one does (within the harness bound). -/
theorem nesf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nesf2) : Correct p e nesf2Sem :=
  (nesf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`. -/
def nesf2WitnessAt (e : Nat) : State :=
  argState e 22 0x00000000bf800000#64 0x00000000bf800000#64 0 0

/-- On `nesf2WitnessAt`'s inputs, the run takes exactly 22 CUs. -/
def nesf2CuSpec : Spec :=
  { nesf2Spec with
    pre := fun s => s.regs 1 = 0x00000000bf800000#64 ∧ s.regs 2 = 0x00000000bf800000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem nesf2_cu_worst_local : Satisfies Generated.Code.nesf2.prog 0 nesf2CuSpec := by
  vcgen_tac [nesf2CuSpec, nesf2Spec]

/-- `nesf2_cu_worst_local`, wherever a program holds the code. -/
theorem nesf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nesf2) : Satisfies p e nesf2CuSpec :=
  nesf2_cu_worst_local.at_leaf nesf2_leaf h (by pc_free)

/-- The result plus one. -/
def nesf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpSfLe (s.regs 1) (s.regs 2) + 1

theorem nesf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nesf2) :
    ¬ Correct p e { nesf2Sem with post := nesf2PostPlusOne } :=
  have hp : nesf2Sem.pre (nesf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := nesf2Sem) (nesf2_impl_at p e h) (fun _ _ => rfl) (nesf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [nesf2ImplSpec, nesf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem nesf2_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nesf2) :
    ¬ Satisfies p e { nesf2Spec with cuBound := fun _ => 21 } :=
  (nesf2_cu_worst_at p e h).refute_cu (nesf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
