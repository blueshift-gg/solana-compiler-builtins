import Sbpf.VcgenTac
import Builtins.Generated.Code.Roundf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Roundf.Spec
import Builtins.Correct
import Builtins.Float.RoundIntfMath

/-!
# `roundf`: f32 round to nearest, ties away from zero (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the f32 operand in
the low half of `r1` (the high half may hold anything), the result in `r0`, zero-extended;
the wrapper reaches it through `callx` (the call site `Generated/Entries.lean` records).
`roundf` is the libm symbol codegen calls for `f32::round` (`docs/libcalls.md`); source
`src/float/roundf.rs`.

The bytecode (`Builtins.Generated.Code.roundf`, slot `e + k` of a program that holds it from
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
e+7   if r3 > r2 goto +0x9         ; j < 23: e+17
e+8   if r1 > 0x95 goto +0x11      ; E > 149: k
e+9   r2 = -0x8000000000000000 ll
e+11  r0 &= r2                     ; k & 2^63
e+12  if r1 != 0x7e goto +0xd      ; |x| < 0.5: ±0
e+13  r1 = 0x3f80000000000000 ll
e+15  r0 |= r1                     ; 0.5 ≤ |x| < 1: ±1
e+16  goto +0x9
e+17  r1 = -0x200000000 ll
e+19  r1 <<= r2                    ; mask = -2 << 32 << j
e+20  r3 = 0x100000000 ll
e+22  r3 <<= r2                    ; half = 2^(j+32)
e+23  r3 += r0
e+24  r3 &= r1                     ; (k + half) & mask
e+25  r0 = r3
e+26  r0 >>= 0x20
e+27  exit
```

* `j < 23` (`1 ≤ |x| < 2^23`): `(k + half) &&& mask`, half a unit added, then the fraction
  cleared (a carry into the exponent field is the next power of two);
* `E > 149` (`|x| ≥ 2^23`, `±∞`, NaN): `k`;
* `E = 126` (`0.5 ≤ |x| < 1`): `±1`; else (`|x| < 0.5`): `±0`;

all of it `>> 32`, so `r0` is the f32 zero-extended.

Contract (`roundfSpec`, `Roundf/Spec.lean`): `r0 = roundfResult round r1`, the model's
binary32 `roundToIntegral` to nearest, ties away from zero
(`Ieee754/Binary32/RoundToInt.lean`) of the low half of `r1`, zero-extended; a NaN operand
comes back unchanged, bit for bit. The function is a leaf with no load or store: empty
footprint, no call-depth headroom needed.

Proof: `roundf_impl` (the bytecode computes `roundfImpl`, `vcgen_tac`) and `roundfImpl_eq`
(`roundfImpl x = roundfResult round x`, by the range lemmas of
`Builtins/Float/RoundIntfMath.lean`), combined by `Satisfies.mono` into `roundf_verified`.

CU bound 17: the clearing path and `0.5 ≤ |x| < 1` cost 17 each. No vacuity:
`roundf_not_wrong_post` refutes the post with the result plus one for every build;
`roundf_cu_worst` shows that every operand with `1 ≤ |x| < 2^23` takes exactly 17 CUs, so
`roundf_not_cu16` refutes the bound 16 with the operand `1.5` (`program-test`'s
`worst_cu` scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.roundf`): the layer-1 proof runs on the code alone
(`Generated.Code.roundf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Roundf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754 Ieee754.Binary32
open Ieee754.Binary64 (RoundDir roundUp)

/-- The code of `roundf` is a leaf: it stays in its slots and calls nothing. -/
theorem roundf_leaf : Generated.Code.roundf.LeafOk := by leaf_ok

/-- The bytecode of `roundf`, transcribed: each `if` is one of its branches, in order. -/
def roundfImpl (x : BitVec 64) : BitVec 64 :=
  if (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64 then
    (((0x100000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) + (x <<< 32)) &&&
      (0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64))) >>> 32
  else if 0x95#64 < (x >>> 23) &&& 0xff#64 then (x <<< 32) >>> 32
  else if (x >>> 23) &&& 0xff#64 = 0x7e#64 then
    (((x <<< 32) &&& 0x8000000000000000#64) ||| 0x3f80000000000000#64) >>> 32
  else ((x <<< 32) &&& 0x8000000000000000#64) >>> 32

/-- `roundfSpec` with the post `r0 = roundfImpl r1`: the bytecode is the transcription. -/
def roundfImplSpec : Spec :=
  { roundfSpec with post := fun s s' => s'.regs 0 = roundfImpl (s.regs 1) }

/-- The bytecode computes `roundfImpl` within 17 CUs. -/
theorem roundf_impl_local : Satisfies Generated.Code.roundf.prog 0 roundfImplSpec := by
  vcgen_tac [roundfImplSpec, roundfSpec, roundfImpl]

theorem roundf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.roundf) :
    Satisfies p e roundfImplSpec :=
  roundf_impl_local.at_leaf roundf_leaf h (by pc_free)

/-- The transcription is the spec's result on every register. -/
theorem roundfImpl_eq (x : BitVec 64) : roundfImpl x = roundfResult Binary32.round x := by
  unfold roundfImpl Binary32.round
  have hk := rif_k_toNat x
  have hX := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  by_cases hg : (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64
  · obtain ⟨h1, h2⟩ := (rif_j_lt_iff x).1 hg
    rw [ite_eq_left hg, rif_j_toNat x h1 h2]
    have hroom := rif_room x (by omega)
    have hJ := Nat.two_pow_pos (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)
    have hJ22 : 2 ^ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
    have hK2 : 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) = 2 * 2 ^ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) := by
      rw [show 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hz : ((0x100000000#64 <<< (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) + (x <<< 32)).toNat =
        ((x.toNat % 2 ^ 32) + 2 ^ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) * 2 ^ 32 := by
      rw [BitVec.toNat_add, rif_half_toNat _ (by omega), hk, Nat.pow_add 2 (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) 32]
      generalize 2 ^ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) = P at *
      have hb : x.toNat % 2 ^ 32 + P < 2 ^ 32 := by omega
      rw [← Nat.add_mul, Nat.add_comm P, Nat.mod_eq_of_lt (by omega)]
    have ht := rif_clear_top _ _ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) hz (by omega)
    rw [show 149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 + 1 = 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 by omega,
      rif_add_clear _ _ _ (by omega)] at ht
    rw [BitVec.and_comm, rif_result_general .nearestAway x h1 h2
      (if 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) ≤ (x.toNat % 2 ^ 32) % 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) + 2 ^ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) then 1 else 0)
      (by split <;> omega) ?hup]
    · apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ ht, BitVec.toNat_ofNat]
      have := Nat.div_mul_le_self (x.toNat % 2 ^ 32) (2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8))
      have : 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.mod_eq_of_lt (by split <;> omega)).symm
    · simp only [roundUp, decide_eq_true_eq]
      generalize (x.toNat % 2 ^ 32) % 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) = r
      rw [hK2]
      split <;> split <;> omega
  · rw [ite_eq_right hg]
    by_cases hb : 0x95#64 < (x >>> 23) &&& 0xff#64
    · rw [ite_eq_left hb, rif_result_big _ x ((rif_e_gt_iff x).1 hb)]
      apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ hk, BitVec.toNat_ofNat]
      omega
    · have h1 := mt (rif_j_lt_iff x).2 hg
      have h2 := mt (rif_e_gt_iff x).2 hb
      have he := rif_e_toNat x
      rw [ite_eq_right hb, rif_result_small _ x (by omega)]
      have hf := Nat.mod_lt (x.toNat % 2 ^ 32) (show 0 < 2 ^ 23 by decide)
      by_cases h126 : (x >>> 23) &&& 0xff#64 = 0x7e#64
      · -- `0.5 ≤ |x| < 1`: `±1`
        have hE : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 126 := by rw [h126] at he; simp at he; omega
        rw [ite_eq_left h126, rif_k_sign_one]
        have hup : roundUp .nearestAway (decide (2 ^ 31 ≤ (x.toNat % 2 ^ 32))) 0
            (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then (x.toNat % 2 ^ 32) % 2 ^ 23 else 2 ^ 23 + (x.toNat % 2 ^ 32) % 2 ^ 23)
            (2 ^ (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) = true := by
          simp only [roundUp, hE, decide_eq_true_eq]
          simp only [Nat.reduceEqDiff, ite_false]
          omega
        rw [hup]
        by_cases h : 2 ^ 31 ≤ (x.toNat % 2 ^ 32) <;> simp only [h, decide_true, decide_false,
          ite_true, ite_false, Bool.false_eq_true]
      · -- `|x| < 0.5`: `±0`
        have hE : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 ≠ 126 := by
          intro h; apply h126; apply BitVec.eq_of_toNat_eq; rw [he, h]; rfl
        rw [ite_eq_right h126, rif_k_sign]
        have hup : roundUp .nearestAway (decide (2 ^ 31 ≤ (x.toNat % 2 ^ 32))) 0
            (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then (x.toNat % 2 ^ 32) % 2 ^ 23 else 2 ^ 23 + (x.toNat % 2 ^ 32) % 2 ^ 23)
            (2 ^ (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) = false := by
          simp only [roundUp, decide_eq_false_iff_not, Nat.not_le]
          split
          · have : 2 ^ 24 ≤ 2 ^ 149 := Nat.pow_le_pow_right (by decide) (by decide)
            omega
          · have : 2 ^ 25 ≤ 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        rw [hup]
        by_cases h : 2 ^ 31 ≤ (x.toNat % 2 ^ 32) <;> simp only [h, decide_true, decide_false,
          ite_true, ite_false, Bool.false_eq_true] <;> decide

/-- `roundfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem roundfSpec_feasible (p : Program) (e : Nat) : roundfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `roundf`, the same for every build: `roundfSpec` without its bound
(`Builtins/Correct.lean`). -/
def roundfSem : SemSpec := roundfSpec.sem

/-- `roundf` meets `roundfSpec`: `roundf_impl` and `roundfImpl_eq`. -/
theorem roundf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.roundf) :
    Verified p e (roundfSem.withBound roundfSpec.cuBound) :=
  show Verified p e roundfSpec from {
  sat := (roundf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [roundfImplSpec, roundfSpec] at h ⊢; rw [h, roundfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := roundfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `roundf` must meet `roundfSem`: this one does (within the harness
bound). -/
theorem roundf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.roundf) :
    Correct p e roundfSem :=
  (roundf_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `1 ≤ |x| < 2^23`: exactly 17 CUs, the longest path (the conditions are the bytecode's branch
tests). -/
def roundfCuSpec : Spec :=
  { roundfSpec with
    pre := fun s => 17 ≤ s.cu ∧ 0x95#64 - ((s.regs 1 >>> 23) &&& 0xff#64) < 0x17#64
    post := fun s s' => s'.cu + 17 = s.cu }

theorem roundf_cu_worst_local : Satisfies Generated.Code.roundf.prog 0 roundfCuSpec := by
  vcgen_tac [roundfCuSpec, roundfSpec]

theorem roundf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.roundf) :
    Satisfies p e roundfCuSpec :=
  roundf_cu_worst_local.at_leaf roundf_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `1.5` (`0x3fc00000`), 17 CUs. -/
def roundfWitnessAt (e : Nat) : State := argState e 17 0x3fc00000#64 0 0 0

/-- The result plus one. -/
def roundfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = roundfResult Binary32.round (s.regs 1) + 1

theorem roundf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.roundf) :
    ¬ Correct p e { roundfSem with post := roundfPostPlusOne } :=
  have hp : roundfSpec.pre (roundfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := roundfSpec) (roundf_verified_at p e h).sat (roundf_verified_at p e h).cuIndep
    (roundfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [roundfSpec, roundfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem roundf_not_cu16_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.roundf) :
    ¬ Satisfies p e { roundfSpec with cuBound := fun _ => 16 } :=
  (roundf_cu_worst_at p e h).refute_cu (roundfWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
