import Sbpf.VcgenTac
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.FloatundidfMath
import Builtins.Witness
import Builtins.Generated.Code.Floatundidf
import Builtins.Contains
import Builtins.Float.Floatundidf.Spec
import Builtins.Correct

/-!
# `__floatundidf`: u64 to f64 (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the integer is passed
in `r1` (`ldxdw r1, [r10 - 0x18]` right before the `callx r9`
at slot 242), and the result's bit pattern comes back in `r0` (stored with
`stxdw [r10 - 0x10], r0` right after the call).

Contract: `r0` is the bit pattern of the unsigned 64-bit integer `r1` rounded to the
nearest f64, ties to even (`Binary64.ofNat64`; never NaN, `0 ↦ +0`).

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

The bytecode (`e` the slot from which a program holds `Builtins.Generated.Code.floatundidf`, 58 instructions on the nonzero path, 3 on `0`):
`r0 = 0` and exit if `r1 = 0`; else a leading-zero count `lz` (smear the bits right
with six `r |= r >> k`, complement, SWAR popcount), `n = r1 << lz` (top bit set), the
truncated significand `q = n >> 11` (implicit bit included), the dropped bits
`t = n << 53` (round bit at bit 63, sticky bits below), and
`r0 = q - (lz << 52) + ((t - ((t >> 63) & ~q)) >> 63) + 0x43d0000000000000`: the
round-to-nearest-even increment is added to the significand, and its carry rolls into
the exponent field.

Proof, in two layers:

1. `floatundidf_impl` (`vcgen_tac`): the bytecode returns `0` on `0` and
   `undidfCore r1` otherwise, `undidfCore` being its operation-by-operation transcription
   (`Builtins/Float/FloatundidfMath.lean`).
2. `undidfCore_eq` (same file): `undidfCore x = ofNat64 x` for `x ≠ 0`. The leading-zero
   count is `63 - log2 x` (`clzSmear_eq`, then `clzPopc_table` over the 64 values), and the
   rounding is matched with the model through the reusable lemmas of
   `Builtins/Float/Round.lean` (`roundExact_mul_pow`, `roundExact_normal`,
   `shiftRightRNE_eq_add`).

`floatundidf_verified` combines them with `Satisfies.mono`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `floatundidf_not_wrong_post` refutes the
post with the result plus one (input `1`); `floatundidf_cu_exact` shows every run takes
exactly 3 (on `0`) or 58 CUs, so `floatundidf_not_cu57` refutes the bound 57.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.floatundidf`): the layer-1 proofs run on the code alone
(`Generated.Code.floatundidf.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Floatundidf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__floatundidf` is a leaf: it stays in its slots and calls nothing. -/
theorem floatundidf_leaf : Generated.Code.floatundidf.LeafOk := by leaf_ok

/-- `floatundidfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem floatundidfSpec_feasible (p : Program) (e : Nat) : floatundidfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The bytecode computes its transcription: `0` on `0`, else `undidfCore`
(`Builtins/Float/FloatundidfMath.lean`). -/
def floatundidfImplSpec : Spec :=
  { floatundidfSpec with
    post := fun s s' =>
      (s.regs 1 = 0 → s'.regs 0 = 0) ∧ (s.regs 1 ≠ 0 → s'.regs 0 = undidfCore (s.regs 1)) }

/-- Layer 1: the bytecode computes `floatundidfImplSpec` (symbolic execution of both paths). -/
theorem floatundidf_impl_local : Satisfies Generated.Code.floatundidf.prog 0 floatundidfImplSpec := by
  vcgen_tac [floatundidfImplSpec, floatundidfSpec, undidfCore, clzSmear, clzPopc]

/-- `floatundidf_impl_local`, wherever a program holds the code. -/
theorem floatundidf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatundidf) : Satisfies p e floatundidfImplSpec :=
  floatundidf_impl_local.at_leaf floatundidf_leaf h (by pc_free)

/-- The semantics of `__floatundidf`, the same for every build: `floatundidfSpec` without its bound
(`Builtins/Correct.lean`). -/
def floatundidfSem : SemSpec := floatundidfSpec.sem

/-- `__floatundidf` meets `floatundidfSpec`. -/
theorem floatundidf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatundidf) : Verified p e (floatundidfSem.withBound floatundidfSpec.cuBound) :=
  show Verified p e floatundidfSpec from {
  sat := (floatundidf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ ⟨h0, h1⟩ => by
      show s'.regs 0 = ofNat64 (s.regs 1)
      by_cases hx : s.regs 1 = 0
      · rw [h0 hx, hx]; decide
      · rw [h1 hx, undidfCore_eq _ hx])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (floatundidfSpec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatundidf` must meet `floatundidfSem`: this one does (within the harness bound). -/
theorem floatundidf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatundidf) : Correct p e floatundidfSem :=
  (floatundidf_verified_at p e h).correct

/-! ## No vacuity -/

/-- The exact cost: 3 CUs on `0` (the early exit), 58 otherwise (straight-line). -/
def floatundidfCuSpec : Spec :=
  { floatundidfSpec with
    pre := fun s => 58 ≤ s.cu
    post := fun s s' =>
      (s.regs 1 = 0 → s'.cu + 3 = s.cu) ∧ (s.regs 1 ≠ 0 → s'.cu + 58 = s.cu) }

/-- Every run costs exactly what `floatundidfCuSpec` says. -/
theorem floatundidf_cu_exact_local : Satisfies Generated.Code.floatundidf.prog 0 floatundidfCuSpec := by
  vcgen_tac [floatundidfCuSpec, floatundidfSpec]

/-- `floatundidf_cu_exact_local`, wherever a program holds the code. -/
theorem floatundidf_cu_exact_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatundidf) : Satisfies p e floatundidfCuSpec :=
  floatundidf_cu_exact_local.at_leaf floatundidf_leaf h (by pc_free)

/-- A concrete call at slot `e`: the integer `1` (result `1.0`, `0x3ff0000000000000`), 58 CUs. -/
def floatundidfWitnessAt (e : Nat) : State := argState e 58 1#64 0 0 0

/-- The result plus one. -/
def floatundidfPostPlusOne (s s' : State) : Prop := s'.regs 0 = ofNat64 (s.regs 1) + 1

/-- The post with the result plus one fails on the input `1`. -/
theorem floatundidf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatundidf) :
    ¬ Correct p e
      { floatundidfSem with post := floatundidfPostPlusOne } :=
  have hp : floatundidfSpec.pre (floatundidfWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floatundidfSpec) (floatundidf_verified_at p e h).sat (floatundidf_verified_at p e h).cuIndep (floatundidfWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [floatundidfSpec, floatundidfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- The nonzero path takes exactly 58 CUs, so the bound 57 fails. -/
theorem floatundidf_not_cu57_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatundidf) :
    ¬ Satisfies p e { floatundidfSpec with cuBound := fun _ => 57 } :=
  (floatundidf_cu_exact_at p e h).refute_cu (floatundidfWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) (show 58 ≤ 58 from Nat.le_refl _) rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc)
    (fun _ h => h.2 (by decide_pc)) (by decide_pc)

end Builtins.Float
