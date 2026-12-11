import Sbpf.VcgenTac
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.Cmp
import Builtins.Witness
import Builtins.Generated.Code.Gedf2
import Builtins.Contains
import Builtins.Float.Gedf2.Spec
import Builtins.Correct

/-!
# `__gedf2`: f64 comparison, `a ≥ b` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`
(`ldxdw r2, [r10 - 0x18]; ldxdw r1, [r10 - 0x20]` right before the `callx r9` at slot
325), and the result comes back in `r0` (stored with `stxdw [r10 - 0x10], r0` right
after the call).

Contract: the libgcc predicate contract: `r0`, read as a signed 64-bit integer, is
`≥ 0` exactly when `a ≥ b` (`Binary64.ge`), which is false when either operand is NaN
(`-0 ≥ +0` holds). Also, `r0` is `-1`, `0` or
`1` as a 64-bit value (sign-extended), so a caller that reads only the low 32 bits as
an `i32`, as LLVM types the comparison libcalls, gets the same answer. Which of the
three is returned is pinned only through the predicate.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 27`, `e` the slot from which a program holds `Builtins.Generated.Code.gedf2`; the same 26 instructions as
`__gtdf2`, the two `lddw` taking two slots each) is `cmp_f64_gt_ge` of
`src/float/cmp.rs`: `-1` if either operand's bits below the sign exceed `0x7ff0000000000000` (NaN); `0` if both are
`±0`; otherwise the signed comparison of the bit patterns (`-1`/`0`/`1` for
`<`/`=`/`>`), reversed when both sign bits are set.

Proof, in two layers:

1. `gedf2_impl`: the bytecode computes `cmpGtGe (r1) (r2)`, the transcription of the
   Rust source in `Builtins/Float/Cmp.lean` (`vcgen_tac`; the `if` conditions of
   `cmpGtGe` are the ones the bytecode tests).
2. `Cmp.lean`: `cmpGtGe_range` (`-1`, `0` or `1`) and `cmpGtGe_ge` (`0 ≤ r ↔ ge a b`),
   pure statements about the reference model, with no reference to the bytecode.

`gedf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `gedf2_not_wrong_post` refutes the
post with the result plus one (on `a = b = -1.0`, where the result is `0`).
`gedf2_cu_worst` shows that `a = b = -1.0` (both negative and equal: the longest path)
takes exactly 22 CUs, so `gedf2_not_cu21` refutes the bound 21.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.gedf2`): the layer-1 proofs run on the code alone
(`Generated.Code.gedf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Gedf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__gedf2` is a leaf: it stays in its slots and calls nothing. -/
theorem gedf2_leaf : Generated.Code.gedf2.LeafOk := by leaf_ok

/-- `gedf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem gedf2Spec_feasible (p : Program) (e : Nat) : gedf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `cmpGtGe` of its inputs. -/
def gedf2ImplSpec : Spec :=
  { gedf2Spec with post := fun s s' => s'.regs 0 = cmpGtGe (s.regs 1) (s.regs 2) }

/-- `__gedf2` computes `cmpGtGe r1 r2` within 22 CUs, writing no memory. -/
theorem gedf2_impl_local : Satisfies Generated.Code.gedf2.prog 0 gedf2ImplSpec := by
  vcgen_tac [gedf2ImplSpec, gedf2Spec, cmpGtGe]

/-- `gedf2_impl_local`, wherever a program holds the code. -/
theorem gedf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gedf2) : Satisfies p e gedf2ImplSpec :=
  gedf2_impl_local.at_leaf gedf2_leaf h (by pc_free)

/-- The semantics of `__gedf2`, the same for every build: `gedf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def gedf2Sem : SemSpec := gedf2Spec.sem

/-- `__gedf2` meets `gedf2Spec`: layer 1 (`gedf2_impl`) and layer 2
(`cmpGtGe_range`, `cmpGtGe_ge`). -/
theorem gedf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gedf2) : Verified p e (gedf2Sem.withBound gedf2Spec.cuBound) :=
  show Verified p e gedf2Spec from {
  sat := (gedf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [gedf2ImplSpec] at h
      simp only [gedf2Spec, h]
      exact ⟨cmpGtGe_range _ _, cmpGtGe_ge _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (gedf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__gedf2` must meet `gedf2Sem`: this one does (within the harness bound). -/
theorem gedf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gedf2) : Correct p e gedf2Sem :=
  (gedf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbff0000000000000`): both negative and equal, the longest path. -/
def gedf2WitnessAt (e : Nat) : State :=
  argState e 22 0xbff0000000000000#64 0xbff0000000000000#64 0 0

/-- On `gedf2WitnessAt`'s inputs, the run takes exactly 22 CUs. -/
def gedf2CuSpec : Spec :=
  { gedf2Spec with
    pre := fun s => s.regs 1 = 0xbff0000000000000#64 ∧ s.regs 2 = 0xbff0000000000000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem gedf2_cu_worst_local : Satisfies Generated.Code.gedf2.prog 0 gedf2CuSpec := by
  vcgen_tac [gedf2CuSpec, gedf2Spec]

/-- `gedf2_cu_worst_local`, wherever a program holds the code. -/
theorem gedf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gedf2) : Satisfies p e gedf2CuSpec :=
  gedf2_cu_worst_local.at_leaf gedf2_leaf h (by pc_free)

/-- The result plus one. -/
def gedf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpGtGe (s.regs 1) (s.regs 2) + 1

theorem gedf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gedf2) :
    ¬ Correct p e { gedf2Sem with post := gedf2PostPlusOne } :=
  have hp : gedf2Sem.pre (gedf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := gedf2Sem) (gedf2_impl_at p e h) (fun _ _ => rfl) (gedf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [gedf2ImplSpec, gedf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem gedf2_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.gedf2) :
    ¬ Satisfies p e { gedf2Spec with cuBound := fun _ => 21 } :=
  (gedf2_cu_worst_at p e h).refute_cu (gedf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
