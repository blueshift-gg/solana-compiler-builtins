import Sbpf.VcgenTac
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.CmpSf
import Builtins.Witness
import Builtins.Generated.Code.Eqsf2
import Builtins.Contains
import Builtins.Float.Eqsf2.Spec
import Builtins.Correct

/-!
# `__eqsf2`: f32 comparison, `a = b` (proved, for any program that holds its code)

ABI: an f32 argument travels in a 64-bit register, its bits in the low half. LLVM's callers
zero-extend it (`r1 <<= 32; r1 >>= 32` before the call, or an `ldxw`), but the spec assumes
nothing about the high half, and the bytecode reads only the low half (the masks with
`0x7fffffff` and the shifts left by 32). `a` is in `r1`, `b` in `r2`; the harness calls
the symbol through a `callx` with the payload's registers as they are (high halves set in
some scenarios), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `leResultSf` (`Builtins/Float/CmpSfSpec.lean`) of the low halves: `-1`, `0`, `1` (as a 64-bit value, sign-extended) for `a < b`, `a = b` (`-0 = +0`), `a > b`, and `1` if either operand is NaN. The spec states `= 0` iff `Binary32.eq a b` for both the `i64` and the `i32` reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (26 instructions, `__lesf2`, `__ltsf2`, `__eqsf2` and `__nesf2`
byte-identical) is `cmp_f32_le` of `src/float/cmpsf.rs`, `__gesf2`'s algorithm with `1`
for unordered.

Proof, in two layers:

1. `eqsf2_impl`: the bytecode computes `cmpSfLe (r1) (r2)`, the transcription of the Rust
   source in `Builtins/Float/CmpSf.lean` (`vcgen_tac`).
2. `CmpSf.lean`: `cmpSfLe_eq_leResultSf`, `leResultSf_eq`, `lo32_leResultSf_eq`, pure statements about the reference model, with no reference
   to the bytecode.

`eqsf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `eqsf2_not_wrong_post` refutes the post with
the result plus one (`a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`). `eqsf2_cu_worst` shows that this input takes exactly 22
CUs (the longest path), so `eqsf2_not_cu21` refutes the bound 21.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.eqsf2`): the layer-1 proofs run on the code alone
(`Generated.Code.eqsf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Eqsf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `__eqsf2` is a leaf: it stays in its slots and calls nothing. -/
theorem eqsf2_leaf : Generated.Code.eqsf2.LeafOk := by leaf_ok

/-- `eqsf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem eqsf2Spec_feasible (p : Program) (e : Nat) : eqsf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `cmpSfLe` of its inputs. -/
def eqsf2ImplSpec : Spec :=
  { eqsf2Spec with post := fun s s' => s'.regs 0 = cmpSfLe (s.regs 1) (s.regs 2) }

/-- `__eqsf2` computes `cmpSfLe r1 r2` within 22 CUs, writing no memory. -/
theorem eqsf2_impl_local : Satisfies Generated.Code.eqsf2.prog 0 eqsf2ImplSpec := by
  vcgen_tac [eqsf2ImplSpec, eqsf2Spec, cmpSfLe]

/-- `eqsf2_impl_local`, wherever a program holds the code. -/
theorem eqsf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.eqsf2) : Satisfies p e eqsf2ImplSpec :=
  eqsf2_impl_local.at_leaf eqsf2_leaf h (by pc_free)

/-- The semantics of `__eqsf2`, the same for every build: `eqsf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def eqsf2Sem : SemSpec := eqsf2Spec.sem

/-- `__eqsf2` meets `eqsf2Spec`: layer 1 (`eqsf2_impl`) and layer 2. -/
theorem eqsf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.eqsf2) : Verified p e (eqsf2Sem.withBound eqsf2Spec.cuBound) :=
  show Verified p e eqsf2Spec from {
  sat := (eqsf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [eqsf2ImplSpec] at h
      simp only [eqsf2Spec]
      rw [h, cmpSfLe_eq_leResultSf]
      exact ⟨rfl, leResultSf_eq _ _, lo32_leResultSf_eq _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (eqsf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__eqsf2` must meet `eqsf2Sem`: this one does (within the harness bound). -/
theorem eqsf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.eqsf2) : Correct p e eqsf2Sem :=
  (eqsf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`. -/
def eqsf2WitnessAt (e : Nat) : State :=
  argState e 22 0x00000000bf800000#64 0x00000000bf800000#64 0 0

/-- On `eqsf2WitnessAt`'s inputs, the run takes exactly 22 CUs. -/
def eqsf2CuSpec : Spec :=
  { eqsf2Spec with
    pre := fun s => s.regs 1 = 0x00000000bf800000#64 ∧ s.regs 2 = 0x00000000bf800000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem eqsf2_cu_worst_local : Satisfies Generated.Code.eqsf2.prog 0 eqsf2CuSpec := by
  vcgen_tac [eqsf2CuSpec, eqsf2Spec]

/-- `eqsf2_cu_worst_local`, wherever a program holds the code. -/
theorem eqsf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.eqsf2) : Satisfies p e eqsf2CuSpec :=
  eqsf2_cu_worst_local.at_leaf eqsf2_leaf h (by pc_free)

/-- The result plus one. -/
def eqsf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpSfLe (s.regs 1) (s.regs 2) + 1

theorem eqsf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.eqsf2) :
    ¬ Correct p e { eqsf2Sem with post := eqsf2PostPlusOne } :=
  have hp : eqsf2Sem.pre (eqsf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := eqsf2Sem) (eqsf2_impl_at p e h) (fun _ _ => rfl) (eqsf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [eqsf2ImplSpec, eqsf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem eqsf2_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.eqsf2) :
    ¬ Satisfies p e { eqsf2Spec with cuBound := fun _ => 21 } :=
  (eqsf2_cu_worst_at p e h).refute_cu (eqsf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
