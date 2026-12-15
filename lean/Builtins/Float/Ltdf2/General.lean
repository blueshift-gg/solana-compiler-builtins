import Sbpf.VcgenTac
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.CmpLe
import Builtins.Witness
import Builtins.Generated.Code.Ltdf2
import Builtins.Contains
import Builtins.Float.Ltdf2.Spec
import Builtins.Correct

/-!
# `__ltdf2`: f64 comparison, `a < b` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` and `b` are
passed as their IEEE-754 bit patterns, `a` in `r1` and `b` in `r2`, through a `callx`
(slot 624), and the result comes back in `r0`.

Contract: `r0` is compiler-builtins' value, `leResult` (`Builtins/Float/CmpSpec.lean`): `-1`, `0`,
`1` (as a 64-bit value, sign-extended) for `a < b`, `a = b` (`-0 = +0`), `a > b`, and
`1` if either operand is NaN. LLVM lowers `a < b` to `__ltdf2(a, b) < 0` on the low 32
bits; the spec states `< 0` iff `Binary64.lt a b` for both the `i64` and the `i32`
reading.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

The bytecode (slots `e .. e + 27`, `e` the slot from which a program holds `Builtins.Generated.Code.ltdf2`; the same 26 instructions as
`__ledf2`, `__ltdf2`, `__eqdf2` and `__nedf2`, the two `lddw` taking two slots each) is
`cmp_f64_le` of `src/float/cmp.rs`, `__gedf2`'s algorithm with `1` for unordered: `1`
if either operand's bits below the sign exceed `0x7ff0000000000000` (NaN); `0` if both
are `±0`; otherwise the signed comparison of the bit patterns (`-1`/`0`/`1` for
`<`/`=`/`>`), reversed when both sign bits are set.

Proof, in two layers:

1. `ltdf2_impl`: the bytecode computes `cmpLe (r1) (r2)`, the transcription of the
   Rust source in `Builtins/Float/CmpLe.lean` (`vcgen_tac`).
2. `CmpLe.lean`: `cmpLe_eq_leResult`, `leResult_lt`, `lo32_leResult_lt`, pure statements about the reference model, with no reference
   to the bytecode.

`ltdf2_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `ltdf2_not_wrong_post` refutes the
post with the result plus one (`a = b = -1.0` (`0xbff0000000000000`): both negative and equal, the longest path; the result is `0`).
`ltdf2_cu_worst` shows that this input takes exactly 22 CUs (the longest path), so
`ltdf2_not_cu21` refutes the bound 21.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.ltdf2`): the layer-1 proofs run on the code alone
(`Generated.Code.ltdf2.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Ltdf2.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__ltdf2` is a leaf: it stays in its slots and calls nothing. -/
theorem ltdf2_leaf : Generated.Code.ltdf2.LeafOk := by leaf_ok

/-- `ltdf2Spec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem ltdf2Spec_feasible (p : Program) (e : Nat) : ltdf2Spec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- Layer 1: the bytecode's result is the transcription `cmpLe` of its inputs. -/
def ltdf2ImplSpec : Spec :=
  { ltdf2Spec with post := fun s s' => s'.regs 0 = cmpLe (s.regs 1) (s.regs 2) }

/-- `__ltdf2` computes `cmpLe r1 r2` within 22 CUs, writing no memory. -/
theorem ltdf2_impl_local : Satisfies Generated.Code.ltdf2.prog 0 ltdf2ImplSpec := by
  vcgen_tac [ltdf2ImplSpec, ltdf2Spec, cmpLe]

/-- `ltdf2_impl_local`, wherever a program holds the code. -/
theorem ltdf2_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ltdf2) : Satisfies p e ltdf2ImplSpec :=
  ltdf2_impl_local.at_leaf ltdf2_leaf h (by pc_free)

/-- The semantics of `__ltdf2`, the same for every build: `ltdf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def ltdf2Sem : SemSpec := ltdf2Spec.sem

/-- `__ltdf2` meets `ltdf2Spec`: layer 1 (`ltdf2_impl`) and layer 2. -/
theorem ltdf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ltdf2) : Verified p e (ltdf2Sem.withBound ltdf2Spec.cuBound) :=
  show Verified p e ltdf2Spec from {
  sat := (ltdf2_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [ltdf2ImplSpec] at h
      simp only [ltdf2Spec]
      rw [h, cmpLe_eq_leResult]
      exact ⟨rfl, leResult_lt _ _, lo32_leResult_lt _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (ltdf2Spec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__ltdf2` must meet `ltdf2Sem`: this one does (within the harness bound). -/
theorem ltdf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ltdf2) : Correct p e ltdf2Sem :=
  (ltdf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- `a = b = -1.0` (`0xbff0000000000000`): both negative and equal, the longest path; the result is `0`. -/
def ltdf2WitnessAt (e : Nat) : State :=
  argState e 22 0xbff0000000000000#64 0xbff0000000000000#64 0 0

/-- On `ltdf2WitnessAt`'s inputs, the run takes exactly 22 CUs. -/
def ltdf2CuSpec : Spec :=
  { ltdf2Spec with
    pre := fun s => s.regs 1 = 0xbff0000000000000#64 ∧ s.regs 2 = 0xbff0000000000000#64 ∧
      22 ≤ s.cu
    post := fun s s' => s'.cu + 22 = s.cu }

theorem ltdf2_cu_worst_local : Satisfies Generated.Code.ltdf2.prog 0 ltdf2CuSpec := by
  vcgen_tac [ltdf2CuSpec, ltdf2Spec]

/-- `ltdf2_cu_worst_local`, wherever a program holds the code. -/
theorem ltdf2_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ltdf2) : Satisfies p e ltdf2CuSpec :=
  ltdf2_cu_worst_local.at_leaf ltdf2_leaf h (by pc_free)

/-- The result plus one. -/
def ltdf2PostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = cmpLe (s.regs 1) (s.regs 2) + 1

theorem ltdf2_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ltdf2) :
    ¬ Correct p e { ltdf2Sem with post := ltdf2PostPlusOne } :=
  have hp : ltdf2Sem.pre (ltdf2WitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sem := ltdf2Sem) (ltdf2_impl_at p e h) (fun _ _ => rfl) (ltdf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [ltdf2ImplSpec, ltdf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem ltdf2_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ltdf2) :
    ¬ Satisfies p e { ltdf2Spec with cuBound := fun _ => 21 } :=
  (ltdf2_cu_worst_at p e h).refute_cu (ltdf2WitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) ⟨rfl, rfl, Nat.le_refl _⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
