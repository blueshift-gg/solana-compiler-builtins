import Sbpf.VcgenTac
import Ieee754.Binary32
import Builtins.Float.Entry
import Builtins.Float.CmpSf
import Builtins.Witness
import Builtins.Generated.Code.Gtsf2
import Builtins.Contains
import Builtins.Float.Gtsf2.Spec
import Builtins.Correct

/-!
# `__gtsf2`: f32 comparison, `a > b` (proved, for any program that holds its code)

ABI: an f32 argument travels in a 64-bit register, its bits in the low half. LLVM's callers
zero-extend it (`r1 <<= 32; r1 >>= 32` before the call, or an `ldxw`), but the spec assumes
nothing about the high half, and the bytecode reads only the low half (the masks with
`0x7fffffff` and the shifts left by 32). `a` is in `r1`, `b` in `r2`; the harness calls
the symbol through a `callx` with the payload's registers as they are (high halves set in
some scenarios), and the result comes back in `r0`.

Contract: the libgcc predicate contract on the low halves: `r0`, read as a signed 64-bit integer, is `> 0` exactly when `a > b` (`Binary32.gt`), which is false when either operand is NaN. Also, `r0` is `-1`, `0` or `1` as a 64-bit value (sign-extended), so a caller that reads only the low 32 bits as an `i32` gets the same answer.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is empty
and it needs no call-depth headroom.

The bytecode (26 instructions, `__gesf2` and `__gtsf2` byte-identical) is `cmp_f32_gt_ge`
of `src/float/cmpsf.rs`: `-1` if either operand's bits below bit 31 exceed `0x7f800000`
(NaN); `0` if both are `±0`; otherwise the signed comparison of the registers shifted left
by 32 (the `i32` comparison of the low halves; `-1`/`0`/`1` for `<`/`=`/`>`), reversed
when both sign bits are set.

Proof, in two layers:

1. `gtsf2_impl`: the bytecode computes `cmpSfGtGe (r1) (r2)`, the transcription of the Rust
   source in `Builtins/Float/CmpSf.lean` (`vcgen_tac`).
2. `CmpSf.lean`: `cmpSfGtGe_range`, `cmpSfGtGe_gt`, pure statements about the reference model, with no reference
   to the bytecode.

`gtsf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `gtsf2_not_wrong_post` refutes the post with
the result plus one (`a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`). `gtsf2_cu_worst` shows that this input takes exactly 22
CUs (the longest path), so `gtsf2_not_cu21` refutes the bound 21.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.gtsf2`): the layer-1 proofs run on the code alone
(`Generated.Code.gtsf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Gtsf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `__gtsf2` is a leaf: it stays in its slots and calls nothing. -/
theorem gtsf2_leaf : Generated.Code.gtsf2.LeafOk := by leaf_ok

/-- `gtsf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem gtsf2Spec_feasible (p : Program) (e : Nat) : gtsf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `cmpSfGtGe` of its inputs. -/
def gtsf2ImplSpec : Spec :=
  { gtsf2Spec with post := fun s s' => s'.regs 0 = cmpSfGtGe (s.regs 1) (s.regs 2) }

/-- `__gtsf2` computes `cmpSfGtGe r1 r2` within 22 CUs, writing no memory. -/
theorem gtsf2_impl_local : Satisfies Generated.Code.gtsf2.prog 0 gtsf2ImplSpec := by
  vcgen_tac [gtsf2ImplSpec, gtsf2Spec, cmpSfGtGe]

/-- `gtsf2_impl_local`, wherever a program holds the code. -/
theorem gtsf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gtsf2) : Satisfies p e gtsf2ImplSpec :=
  gtsf2_impl_local.at_leaf gtsf2_leaf h (by pc_free)

/-- The semantics of `__gtsf2`, the same for every build: `gtsf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def gtsf2Sem : SemSpec := gtsf2Spec.sem

/-- `__gtsf2` meets `gtsf2Spec`: layer 1 (`gtsf2_impl`) and layer 2. -/
theorem gtsf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gtsf2) : Verified p e (gtsf2Sem.withBound gtsf2Spec.cuBound) :=
  show Verified p e gtsf2Spec from {
  sat := (gtsf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [gtsf2ImplSpec] at h
      simp only [gtsf2Spec, h]
      exact ⟨cmpSfGtGe_range _ _, cmpSfGtGe_gt _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (gtsf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__gtsf2` must meet `gtsf2Sem`: this one does (within the harness bound). -/
theorem gtsf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gtsf2) : Correct p e gtsf2Sem :=
  (gtsf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbf800000`): both negative and equal, the longest path; the result is `0`. -/
def gtsf2WitnessAt (e : Nat) : State :=
  argState e 22 0x00000000bf800000#64 0x00000000bf800000#64 0 0

/-- On `gtsf2WitnessAt`'s inputs, the run takes exactly 22 CUs. -/
def gtsf2CuSpec : Spec :=
  { gtsf2Spec with
    pre := fun s => s.regs 1 = 0x00000000bf800000#64 ∧ s.regs 2 = 0x00000000bf800000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem gtsf2_cu_worst_local : Satisfies Generated.Code.gtsf2.prog 0 gtsf2CuSpec := by
  vcgen_tac [gtsf2CuSpec, gtsf2Spec]

/-- `gtsf2_cu_worst_local`, wherever a program holds the code. -/
theorem gtsf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gtsf2) : Satisfies p e gtsf2CuSpec :=
  gtsf2_cu_worst_local.at_leaf gtsf2_leaf h (by pc_free)

/-- The result plus one. -/
def gtsf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpSfGtGe (s.regs 1) (s.regs 2) + 1

theorem gtsf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gtsf2) :
    ¬ Correct p e { gtsf2Sem with post := gtsf2PostPlusOne } :=
  have hp : gtsf2Sem.pre (gtsf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := gtsf2Sem) (gtsf2_impl_at p e h) (fun _ _ => rfl) (gtsf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [gtsf2ImplSpec, gtsf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem gtsf2_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gtsf2) :
    ¬ Satisfies p e { gtsf2Spec with cuBound := fun _ => 21 } :=
  (gtsf2_cu_worst_at p e h).refute_cu (gtsf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
