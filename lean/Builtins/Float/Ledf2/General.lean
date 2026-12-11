import Sbpf.VcgenTac
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.CmpLe
import Builtins.Witness
import Builtins.Generated.Code.Ledf2
import Builtins.Contains
import Builtins.Float.Ledf2.Spec
import Builtins.Correct

/-!
# `__ledf2`: f64 comparison, `a ≤ b` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(slot 552), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `leResult` (`Builtins/Float/CmpSpec.lean`): `-1`, `0`,
`1` (as a 64-bit value, sign-extended) for `a < b`, `a = b` (`-0 = +0`), `a > b`, and
`1` if either operand is NaN. LLVM lowers `a <= b` to `__ledf2(a, b) <= 0` on the low 32
bits, sign-extended; the spec states `≤ 0` iff `Binary64.le a b` for both the `i64` and
the `i32` reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 27`, `e` the slot from which a program holds `Builtins.Generated.Code.ledf2`; the same 26 instructions as
`__ledf2`, `__ltdf2`, `__eqdf2` and `__nedf2`, the two `lddw` taking two slots each) is
`cmp_f64_le` of `src/float/cmp.rs`, `__gedf2`'s algorithm with `1` for unordered: `1`
if either operand's bits below the sign exceed `0x7ff0000000000000` (NaN); `0` if both
are `±0`; otherwise the signed comparison of the bit patterns (`-1`/`0`/`1` for
`<`/`=`/`>`), reversed when both sign bits are set.

Proof, in two layers:

1. `ledf2_impl`: the bytecode computes `cmpLe (r1) (r2)`, the transcription of the
   Rust source in `Builtins/Float/CmpLe.lean` (`vcgen_tac`).
2. `CmpLe.lean`: `cmpLe_eq_leResult`, `leResult_le`, `lo32_leResult_le`, pure statements about the reference model, with no reference
   to the bytecode.

`ledf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `ledf2_not_wrong_post` refutes the
post with the result plus one (`a = b = -1.0` (`0xbff0000000000000`): both negative and equal, the longest path; the result is `0`).
`ledf2_cu_worst` shows that this input takes exactly 22 CUs (the longest path), so
`ledf2_not_cu21` refutes the bound 21.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.ledf2`): the layer-1 proofs run on the code alone
(`Generated.Code.ledf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Ledf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__ledf2` is a leaf: it stays in its slots and calls nothing. -/
theorem ledf2_leaf : Generated.Code.ledf2.LeafOk := by leaf_ok

/-- `ledf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem ledf2Spec_feasible (p : Program) (e : Nat) : ledf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `cmpLe` of its inputs. -/
def ledf2ImplSpec : Spec :=
  { ledf2Spec with post := fun s s' => s'.regs 0 = cmpLe (s.regs 1) (s.regs 2) }

/-- `__ledf2` computes `cmpLe r1 r2` within 22 CUs, writing no memory. -/
theorem ledf2_impl_local : Satisfies Generated.Code.ledf2.prog 0 ledf2ImplSpec := by
  vcgen_tac [ledf2ImplSpec, ledf2Spec, cmpLe]

/-- `ledf2_impl_local`, wherever a program holds the code. -/
theorem ledf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ledf2) : Satisfies p e ledf2ImplSpec :=
  ledf2_impl_local.at_leaf ledf2_leaf h (by pc_free)

/-- The semantics of `__ledf2`, the same for every build: `ledf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def ledf2Sem : SemSpec := ledf2Spec.sem

/-- `__ledf2` meets `ledf2Spec`: layer 1 (`ledf2_impl`) and layer 2. -/
theorem ledf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ledf2) : Verified p e (ledf2Sem.withBound ledf2Spec.cuBound) :=
  show Verified p e ledf2Spec from {
  sat := (ledf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [ledf2ImplSpec] at h
      simp only [ledf2Spec]
      rw [h, cmpLe_eq_leResult]
      exact ⟨rfl, leResult_le _ _, lo32_leResult_le _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (ledf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__ledf2` must meet `ledf2Sem`: this one does (within the harness bound). -/
theorem ledf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ledf2) : Correct p e ledf2Sem :=
  (ledf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbff0000000000000`): both negative and equal, the longest path; the result is `0`. -/
def ledf2WitnessAt (e : Nat) : State :=
  argState e 22 0xbff0000000000000#64 0xbff0000000000000#64 0 0

/-- On `ledf2WitnessAt`'s inputs, the run takes exactly 22 CUs. -/
def ledf2CuSpec : Spec :=
  { ledf2Spec with
    pre := fun s => s.regs 1 = 0xbff0000000000000#64 ∧ s.regs 2 = 0xbff0000000000000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem ledf2_cu_worst_local : Satisfies Generated.Code.ledf2.prog 0 ledf2CuSpec := by
  vcgen_tac [ledf2CuSpec, ledf2Spec]

/-- `ledf2_cu_worst_local`, wherever a program holds the code. -/
theorem ledf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ledf2) : Satisfies p e ledf2CuSpec :=
  ledf2_cu_worst_local.at_leaf ledf2_leaf h (by pc_free)

/-- The result plus one. -/
def ledf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpLe (s.regs 1) (s.regs 2) + 1

theorem ledf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ledf2) :
    ¬ Correct p e { ledf2Sem with post := ledf2PostPlusOne } :=
  have hp : ledf2Sem.pre (ledf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := ledf2Sem) (ledf2_impl_at p e h) (fun _ _ => rfl) (ledf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [ledf2ImplSpec, ledf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem ledf2_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ledf2) :
    ¬ Satisfies p e { ledf2Spec with cuBound := fun _ => 21 } :=
  (ledf2_cu_worst_at p e h).refute_cu (ledf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
