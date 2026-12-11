import Sbpf.VcgenTac
import Builtins.Float.Entry
import Builtins.Float.FloatdidfMath
import Builtins.Witness
import Builtins.Generated.Code.Floatdidf
import Builtins.Contains
import Builtins.Float.Floatdidf.Spec
import Builtins.Correct

/-!
# `__floatdidf`: i64 to f64 (proved, for any program that holds its code)

ABI: the `i64` in `r1`, the result's bit pattern in `r0`.

Contract: `r0 = ofInt64 r1`, the `i64` rounded to the nearest f64, ties to even (`0 ↦ +0`,
never NaN).

The bytecode (`e` the slot from which a program holds `Builtins.Generated.Code.floatdidf`, `src/float/floatdidf.rs`): for `r1 < 0`, `r2 = 0x800`
(the sign, folded into the exponent field) and `r1 = -r1` (`e + 58`, jumping back to
`e + 2`). Then on `a = |i|`:

* `a < 2^32` (`a >> 32 = 0`): `u32_bits` from the exponent base `r2 | 0x41d` (exact;
  joins `e + 39`, `+ 42`, `+ 45`, `+ 48`), as in `__floatunsidf`.
* otherwise the binary search normalizes the high word `h = a >> 32` to bit 31, counting
  the shift `n` (its first step compares `a` with `2^48`, out of line at `e + 61`; joins
  `e + 12`, `+ 15`, `+ 18`), then `t = a << n` (top bit on bit 63), `(t >> 1)` rounded to
  nearest even by `+ ((t >> 11) & 1) + 0x1ff` and `>> 10`, plus
  `((r2 | 0x43d) - n) << 52`. `t` is even (`n = 0` only for `|i64::MIN| = 2^63`), so the
  halving is exact, and the sum cannot overflow.

Proof, in two layers:

1. `floatdidf_impl` (`vcgen_tac` with cut points at the joins above, each invariant saying
   that the remaining stage on the live registers is the result, and a last cut at
   `e + 64` with invariant `False`: the dead fall-through of the final `goto` stops there
   instead of running into the next function): the bytecode computes `didfImpl`.
2. `didfImpl_eq` (`FloatdidfMath.lean`): `didfImpl x = ofInt64 x` for every `x`
   (`u32Bits_val` for the exact path; `dS4_eq` for the search, `dTail_val` and
   `round_add_eq` for the rounding).

No vacuity: `floatdidf_not_wrong_post` refutes the post with the result plus one;
`floatdidf_faults` runs `-(2^32 + 1)` (negative, the large path with every step of the
search: 39 CUs) in the kernel with 38 CUs, so `floatdidf_not_cu38` refutes the bound 38.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.floatdidf`): the layer-1 proofs run on the code alone
(`Generated.Code.floatdidf.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Floatdidf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__floatdidf` is a leaf: it stays in its slots and calls nothing. -/
theorem floatdidf_leaf : Generated.Code.floatdidf.LeafOk := by leaf_ok

theorem floatdidfSpec_feasible (p : Program) (e : Nat) : floatdidfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- `floatdidfSpec` with the post `r0 = didfImpl r1`: the bytecode is the transcription. -/
def floatdidfImplSpec : Spec :=
  { floatdidfSpec with post := fun s s' => s'.regs 0 = didfImpl (s.regs 1) }

/-- The cut points at the joins of both searches (invariant: the remaining stage gives the
result; variant: the longest remaining path), and `e + 64` (after the last slot). -/
def didfAnnot (e : Nat) : Annot Generated.Code.floatdidf.prog where
  cuts := [e + 12, e + 15, e + 18, e + 39, e + 42, e + 45, e + 48, e + 64]
  inv j :=
    if j = e + 12 then some fun s0 s => dS4 (s.regs 1) (s.regs 4) (s.regs 3) (s.regs 2) = didfImpl (s0.regs 1)
    else if j = e + 15 then some fun s0 s => dS2 (s.regs 1) (s.regs 4) (s.regs 3) (s.regs 2) = didfImpl (s0.regs 1)
    else if j = e + 18 then some fun s0 s => dS1 (s.regs 1) (s.regs 4) (s.regs 3) (s.regs 2) = didfImpl (s0.regs 1)
    else if j = e + 39 then some fun s0 s => u32S8 true (s.regs 1) (s.regs 3) = didfImpl (s0.regs 1)
    else if j = e + 42 then some fun s0 s => u32S4 true (s.regs 1) (s.regs 3) = didfImpl (s0.regs 1)
    else if j = e + 45 then some fun s0 s => u32S2 true (s.regs 1) (s.regs 3) = didfImpl (s0.regs 1)
    else if j = e + 48 then some fun s0 s => u32S1 true (s.regs 1) (s.regs 3) = didfImpl (s0.regs 1)
    else if j = e + 64 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 12 then some fun _ _ => 22
    else if j = e + 15 then some fun _ _ => 19
    else if j = e + 18 then some fun _ _ => 16
    else if j = e + 39 then some fun _ _ => 19
    else if j = e + 42 then some fun _ _ => 16
    else if j = e + 45 then some fun _ _ => 13
    else if j = e + 48 then some fun _ _ => 10
    else if j = e + 64 then some fun _ _ => 0
    else none

/-- Layer 1: the bytecode computes `didfImpl` within 39 CUs. -/
theorem floatdidf_impl_local : Satisfies Generated.Code.floatdidf.prog 0 floatdidfImplSpec := by
  vcgen_unfold (a := didfAnnot 0)
    [floatdidfImplSpec, floatdidfSpec, didfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | (simp_all [u32S8_hi, u32S8_lo, u32S4_hi, u32S4_lo, u32S2_hi, u32S2_lo, u32S1_hi,
        u32S1_zero, u32S1_lo, dS4_hi, dS4_lo, dS2_hi, dS2_lo, dS1_hi, dS1_lo]; done)
    | simp_all [didfImpl, didfAbs, ← BitVec.not_lt]

/-- `floatdidf_impl_local`, wherever a program holds the code. -/
theorem floatdidf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdidf) : Satisfies p e floatdidfImplSpec :=
  floatdidf_impl_local.at_leaf floatdidf_leaf h (by pc_free)

/-- The semantics of `__floatdidf`, the same for every build. -/
def floatdidfSem : SemSpec := floatdidfSpec.sem

theorem floatdidf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdidf) :
    Verified p e (floatdidfSem.withBound floatdidfSpec.cuBound) :=
  show Verified p e floatdidfSpec from {
  sat := (floatdidf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatdidfImplSpec, floatdidfSpec] at h ⊢; rw [h, didfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (floatdidfSpec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatdidf` must meet `floatdidfSem`: this one does. -/
theorem floatdidf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdidf) : Correct p e floatdidfSem :=
  (floatdidf_verified_at p e h).correct

/-! ## No vacuity -/

/-- A concrete call at slot `e`: `-(2^32 + 1)` (`0xfffffffeffffffff`). -/
def floatdidfWitnessAt (e : Nat) : State := argState e 39 0xfffffffeffffffff#64 0 0 0

def floatdidfPostPlusOne (s s' : State) : Prop := s'.regs 0 = ofInt64 (s.regs 1) + 1

theorem floatdidf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdidf) :
    ¬ Correct p e { floatdidfSem with post := floatdidfPostPlusOne } :=
  have hp : floatdidfSpec.pre (floatdidfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floatdidfSpec) (floatdidf_verified_at p e h).sat (floatdidf_verified_at p e h).cuIndep
    (floatdidfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatdidfSpec, floatdidfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 38 CUs, `-(2^32 + 1)` runs out before it returns. -/
theorem floatdidf_faults_local :
    (runRet Generated.Code.floatdidf.prog 300 (argState 0 38 0xfffffffeffffffff#64 0 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `floatdidf_faults_local`, wherever a program holds the code. -/
theorem floatdidf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdidf) :
    (runRet p 300 (argState e 38 0xfffffffeffffffff#64 0 0 0)).isFault =
      true :=
  runRet_at_leaf (s := argState 0 38 0xfffffffeffffffff#64 0 0 0) floatdidf_leaf h rfl
    (argState_frames _ _ _ _ _ _) rfl floatdidf_faults_local trivial

theorem floatdidf_not_cu38_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdidf) :
    ¬ Satisfies p e { floatdidfSpec with cuBound := fun _ => 38 } :=
  Satisfies.refute_fault (argState e 38 0xfffffffeffffffff#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (floatdidf_faults_at p e h)

end Builtins.Float
