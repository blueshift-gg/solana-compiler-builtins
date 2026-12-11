import Sbpf.VcgenTac
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.CmpLe
import Builtins.Witness
import Builtins.Generated.Code.Nedf2
import Builtins.Contains
import Builtins.Float.Nedf2.Spec
import Builtins.Correct

/-!
# `__nedf2`: f64 comparison, `a ≠ b` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(slot 2501), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `leResult` (`Builtins/Float/CmpSpec.lean`): `-1`, `0`,
`1` (as a 64-bit value, sign-extended) for `a < b`, `a = b` (`-0 = +0`), `a > b`, and
`1` if either operand is NaN. LLVM lowers `a != b` (true when unordered) to `__nedf2(a,
b) != 0` on all 64 bits; the spec states `≠ 0` iff `Binary64.eq a b` is false for both
the `i64` and the `i32` reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 27`, `e` the slot from which a program holds `Builtins.Generated.Code.nedf2`; the same 26 instructions as
`__ledf2`, `__ltdf2`, `__eqdf2` and `__nedf2`, the two `lddw` taking two slots each) is
`cmp_f64_le` of `src/float/cmp.rs`, `__gedf2`'s algorithm with `1` for unordered: `1`
if either operand's bits below the sign exceed `0x7ff0000000000000` (NaN); `0` if both
are `±0`; otherwise the signed comparison of the bit patterns (`-1`/`0`/`1` for
`<`/`=`/`>`), reversed when both sign bits are set.

Proof, in two layers:

1. `nedf2_impl`: the bytecode computes `cmpLe (r1) (r2)`, the transcription of the
   Rust source in `Builtins/Float/CmpLe.lean` (`vcgen_tac`).
2. `CmpLe.lean`: `cmpLe_eq_leResult`, `leResult_ne`, `lo32_leResult_ne`, pure statements about the reference model, with no reference
   to the bytecode.

`nedf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `nedf2_not_wrong_post` refutes the
post with the result plus one (`a = b = -1.0` (`0xbff0000000000000`): both negative and equal, the longest path; the result is `0`).
`nedf2_cu_worst` shows that this input takes exactly 22 CUs (the longest path), so
`nedf2_not_cu21` refutes the bound 21.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.nedf2`): the layer-1 proofs run on the code alone
(`Generated.Code.nedf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Nedf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__nedf2` is a leaf: it stays in its slots and calls nothing. -/
theorem nedf2_leaf : Generated.Code.nedf2.LeafOk := by leaf_ok

/-- `nedf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem nedf2Spec_feasible (p : Program) (e : Nat) : nedf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `cmpLe` of its inputs. -/
def nedf2ImplSpec : Spec :=
  { nedf2Spec with post := fun s s' => s'.regs 0 = cmpLe (s.regs 1) (s.regs 2) }

/-- `__nedf2` computes `cmpLe r1 r2` within 22 CUs, writing no memory. -/
theorem nedf2_impl_local : Satisfies Generated.Code.nedf2.prog 0 nedf2ImplSpec := by
  vcgen_tac [nedf2ImplSpec, nedf2Spec, cmpLe]

/-- `nedf2_impl_local`, wherever a program holds the code. -/
theorem nedf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nedf2) : Satisfies p e nedf2ImplSpec :=
  nedf2_impl_local.at_leaf nedf2_leaf h (by pc_free)

/-- The semantics of `__nedf2`, the same for every build: `nedf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def nedf2Sem : SemSpec := nedf2Spec.sem

/-- `__nedf2` meets `nedf2Spec`: layer 1 (`nedf2_impl`) and layer 2. -/
theorem nedf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nedf2) : Verified p e (nedf2Sem.withBound nedf2Spec.cuBound) :=
  show Verified p e nedf2Spec from {
  sat := (nedf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [nedf2ImplSpec] at h
      simp only [nedf2Spec]
      rw [h, cmpLe_eq_leResult]
      exact ⟨rfl, leResult_ne _ _, lo32_leResult_ne _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (nedf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__nedf2` must meet `nedf2Sem`: this one does (within the harness bound). -/
theorem nedf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nedf2) : Correct p e nedf2Sem :=
  (nedf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbff0000000000000`): both negative and equal, the longest path; the result is `0`. -/
def nedf2WitnessAt (e : Nat) : State :=
  argState e 22 0xbff0000000000000#64 0xbff0000000000000#64 0 0

/-- On `nedf2WitnessAt`'s inputs, the run takes exactly 22 CUs. -/
def nedf2CuSpec : Spec :=
  { nedf2Spec with
    pre := fun s => s.regs 1 = 0xbff0000000000000#64 ∧ s.regs 2 = 0xbff0000000000000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem nedf2_cu_worst_local : Satisfies Generated.Code.nedf2.prog 0 nedf2CuSpec := by
  vcgen_tac [nedf2CuSpec, nedf2Spec]

/-- `nedf2_cu_worst_local`, wherever a program holds the code. -/
theorem nedf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nedf2) : Satisfies p e nedf2CuSpec :=
  nedf2_cu_worst_local.at_leaf nedf2_leaf h (by pc_free)

/-- The result plus one. -/
def nedf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpLe (s.regs 1) (s.regs 2) + 1

theorem nedf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nedf2) :
    ¬ Correct p e { nedf2Sem with post := nedf2PostPlusOne } :=
  have hp : nedf2Sem.pre (nedf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := nedf2Sem) (nedf2_impl_at p e h) (fun _ _ => rfl) (nedf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [nedf2ImplSpec, nedf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem nedf2_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.nedf2) :
    ¬ Satisfies p e { nedf2Spec with cuBound := fun _ => 21 } :=
  (nedf2_cu_worst_at p e h).refute_cu (nedf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
