import Sbpf.VcgenTac
import Builtins.Generated.Code.Truncf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Truncf.Spec
import Builtins.Correct
import Builtins.Float.RoundIntfMath

/-!
# `truncf`: f32 round toward zero (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the f32 operand in
the low half of `r1` (the high half may hold anything), the result in `r0`, zero-extended;
the wrapper reaches it through `callx` (the call site `Generated/Entries.lean` records).
`truncf` is the libm symbol codegen calls for `f32::trunc`, `f32::fract` and
`f32::div_euclid` (`docs/libcalls.md`); source `src/float/truncf.rs`.

The bytecode (`Builtins.Generated.Code.truncf`, slot `e + k` of a program that holds it from
slot `e`; an `lddw` takes two slots), with `k = x << 32` (the low half on top), `E = (x >> 23) & 0xff` the
biased exponent of the low half and `j = 0x95 - E` (`149 - E`, wrapping, so `j < 23` is
`127 ≤ E ≤ 149`):

```
e+0   r0 = r1
e+1   r0 <<= 0x20                  ; k
e+2   r1 >>= 0x17
e+3   r1 &= 0xff                   ; E
e+4   r2 = 0x95
e+5   r2 -= r1                     ; j
e+6   r3 = 0x17
e+7   if r3 > r2 goto +0x5         ; j < 23: e+13
e+8   if r1 > 0x95 goto +0x9       ; E > 149: k
e+9   r1 = -0x8000000000000000 ll
e+11  r0 &= r1                     ; k & 2^63
e+12  goto +0x5
e+13  r1 = -0x200000000 ll
e+15  r1 <<= r2                    ; mask = -2 << 32 << j
e+16  r1 &= r0
e+17  r0 = r1                      ; mask & k
e+18  r0 >>= 0x20
e+19  exit
```

* `j < 23` (`1 ≤ |x| < 2^23`): `mask &&& k`, the fraction cleared;
* `E > 149` (`|x| ≥ 2^23`, `±∞`, NaN): `k`;
* else (`|x| < 1`): `k &&& 2^63`, `±0`;

all of it `>> 32`, so `r0` is the f32 zero-extended.

Contract (`truncfSpec`, `Truncf/Spec.lean`): `r0 = roundfResult trunc r1`, the model's
binary32 `roundToIntegral` toward zero (`Ieee754/Binary32/RoundToInt.lean`) of the low half
of `r1`, zero-extended; a NaN operand comes back unchanged, bit for bit. The function is a
leaf with no load or store: empty footprint, no call-depth headroom needed.

Proof: `truncf_impl` (the bytecode computes `truncfImpl`, `vcgen_tac`) and
`truncfImpl_eq` (`truncfImpl x = roundfResult trunc x`, by the range lemmas of
`Builtins/Float/RoundIntfMath.lean`), combined by `Satisfies.mono` into `truncf_verified`.

CU bound 14: both the clearing path and the `|x| < 1` path cost 14. No vacuity:
`truncf_not_wrong_post` refutes the post with the result plus one for every build;
`truncf_cu_worst` shows that every operand with `1 ≤ |x| < 2^23` takes exactly 14 CUs, so
`truncf_not_cu13` refutes the bound 13 with the operand `1.5` (`program-test`'s
`worst_cu` scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.truncf`): the layer-1 proof runs on the code alone
(`Generated.Code.truncf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Truncf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754 Ieee754.Binary32
open Ieee754.Binary64 (RoundDir roundUp)

/-- The code of `truncf` is a leaf: it stays in its slots and calls nothing. -/
theorem truncf_leaf : Generated.Code.truncf.LeafOk := by leaf_ok

/-- The bytecode of `truncf`, transcribed: each `if` is one of its branches, in order. -/
def truncfImpl (x : BitVec 64) : BitVec 64 :=
  if (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64 then
    ((0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) &&& (x <<< 32)) >>> 32
  else if 0x95#64 < (x >>> 23) &&& 0xff#64 then (x <<< 32) >>> 32
  else ((x <<< 32) &&& 0x8000000000000000#64) >>> 32

/-- `truncfSpec` with the post `r0 = truncfImpl r1`: the bytecode is the transcription. -/
def truncfImplSpec : Spec :=
  { truncfSpec with post := fun s s' => s'.regs 0 = truncfImpl (s.regs 1) }

/-- The bytecode computes `truncfImpl` within 14 CUs. -/
theorem truncf_impl_local : Satisfies Generated.Code.truncf.prog 0 truncfImplSpec := by
  vcgen_tac [truncfImplSpec, truncfSpec, truncfImpl]

theorem truncf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncf) :
    Satisfies p e truncfImplSpec :=
  truncf_impl_local.at_leaf truncf_leaf h (by pc_free)

/-- The transcription is the spec's result on every register. -/
theorem truncfImpl_eq (x : BitVec 64) : truncfImpl x = roundfResult Binary32.trunc x := by
  unfold truncfImpl Binary32.trunc
  have hk := rif_k_toNat x
  have hX := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  by_cases hg : (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64
  · obtain ⟨h1, h2⟩ := (rif_j_lt_iff x).1 hg
    rw [ite_eq_left hg, rif_j_toNat x h1 h2,
      rif_result_general .towardZero x h1 h2 0 (by omega) (by simp [roundUp])]
    apply BitVec.eq_of_toNat_eq
    rw [rif_down _ _ (rif_clear_k x _ (by omega)), BitVec.toNat_ofNat,
      show 149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 + 1 = 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8
        by omega]
    have := Nat.div_mul_le_self (x.toNat % 2 ^ 32) (2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8))
    omega
  · rw [ite_eq_right hg]
    by_cases hb : 0x95#64 < (x >>> 23) &&& 0xff#64
    · rw [ite_eq_left hb, rif_result_big _ x ((rif_e_gt_iff x).1 hb)]
      apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ hk, BitVec.toNat_ofNat]
      omega
    · have h1 := mt (rif_j_lt_iff x).2 hg
      have h2 := mt (rif_e_gt_iff x).2 hb
      rw [ite_eq_right hb, rif_result_small _ x (by omega), rif_k_sign]
      simp only [roundUp, Bool.false_eq_true, ite_false]
      by_cases h : 2 ^ 31 ≤ x.toNat % 2 ^ 32 <;> simp only [h, decide_true, decide_false,
        ite_true, ite_false, Bool.false_eq_true] <;> decide

/-- `truncfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem truncfSpec_feasible (p : Program) (e : Nat) : truncfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `truncf`, the same for every build: `truncfSpec` without its bound
(`Builtins/Correct.lean`). -/
def truncfSem : SemSpec := truncfSpec.sem

/-- `truncf` meets `truncfSpec`: `truncf_impl` and `truncfImpl_eq`. -/
theorem truncf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncf) :
    Verified p e (truncfSem.withBound truncfSpec.cuBound) :=
  show Verified p e truncfSpec from {
  sat := (truncf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [truncfImplSpec, truncfSpec] at h ⊢; rw [h, truncfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := truncfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `truncf` must meet `truncfSem`: this one does (within the harness
bound). -/
theorem truncf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncf) :
    Correct p e truncfSem :=
  (truncf_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `1 ≤ |x| < 2^23`: exactly 14 CUs, the longest path (the conditions are the bytecode's branch
tests). -/
def truncfCuSpec : Spec :=
  { truncfSpec with
    pre := fun s => 14 ≤ s.cu ∧ 0x95#64 - ((s.regs 1 >>> 23) &&& 0xff#64) < 0x17#64
    post := fun s s' => s'.cu + 14 = s.cu }

theorem truncf_cu_worst_local : Satisfies Generated.Code.truncf.prog 0 truncfCuSpec := by
  vcgen_tac [truncfCuSpec, truncfSpec]

theorem truncf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncf) :
    Satisfies p e truncfCuSpec :=
  truncf_cu_worst_local.at_leaf truncf_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `1.5` (`0x3fc00000`), 14 CUs. -/
def truncfWitnessAt (e : Nat) : State := argState e 14 0x3fc00000#64 0 0 0

/-- The result plus one. -/
def truncfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = roundfResult Binary32.trunc (s.regs 1) + 1

theorem truncf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncf) :
    ¬ Correct p e { truncfSem with post := truncfPostPlusOne } :=
  have hp : truncfSpec.pre (truncfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := truncfSpec) (truncf_verified_at p e h).sat (truncf_verified_at p e h).cuIndep
    (truncfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [truncfSpec, truncfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem truncf_not_cu13_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.truncf) :
    ¬ Satisfies p e { truncfSpec with cuBound := fun _ => 13 } :=
  (truncf_cu_worst_at p e h).refute_cu (truncfWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
