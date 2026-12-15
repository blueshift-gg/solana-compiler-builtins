import Sbpf.VcgenTac
import Builtins.Generated.Code.Rintf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Rintf.Spec
import Builtins.Correct
import Builtins.Float.RoundIntfMath

/-!
# `rintf`: f32 round to nearest, ties to even (Rust's `round_ties_even`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the f32 operand in
the low half of `r1` (the high half may hold anything), the result in `r0`, zero-extended;
the wrapper reaches it through `callx` (the call site `Generated/Entries.lean` records).
`rintf` is the libm symbol codegen calls for `f32::round_ties_even` (`docs/libcalls.md`);
source `src/float/rintf.rs`.

The bytecode (`Builtins.Generated.Code.rintf`, slot `e + k` of a program that holds it from
slot `e`; an `lddw` takes two slots), with `k = x << 32` (the low half on top), `E = (x >> 23) & 0xff` the
biased exponent of the low half and `j = 0x95 - E` (`149 - E`, wrapping, so `j < 23` is
`127 ≤ E ≤ 149`):

```
e+0   r0 = r1
e+1   r1 >>= 0x17
e+2   r1 &= 0xff                   ; E
e+3   r2 = 0x95
e+4   r2 -= r1                     ; j
e+5   r0 <<= 0x20                  ; k
e+6   r3 = 0x17
e+7   if r3 > r2 goto +0xe         ; j < 23: e+22
e+8   if r1 > 0x95 goto +0x19      ; E > 149: k
e+9   r1 = r0
e+10  r1 >>= 0x20
e+11  r2 = -0x8000000000000000 ll
e+13  r0 &= r2                     ; k & 2^63
e+14  r1 <<= 0x21                  ; |x|'s bits << 33
e+15  r2 = 0x7e00000000000001 ll
e+17  if r2 > r1 goto +0x10        ; |x| ≤ 0.5: ±0
e+18  r1 = 0x3f80000000000000 ll
e+20  r0 |= r1                     ; 0.5 < |x| < 1: ±1
e+21  goto +0xc
e+22  r0 >>= r2                    ; u = k >> j: units bit 33, half 32
e+23  r2 = r0
e+24  r2 >>= 0x21
e+25  r2 &= 0x1                    ; the units bit
e+26  r0 += r2
e+27  r2 = 0xffffffff ll
e+29  r0 += r2                     ; u + units bit + 2^32 - 1
e+30  r2 = 0xb6
e+31  r2 -= r1                     ; 182 - E = j + 33
e+32  r0 >>= 0x21
e+33  r0 <<= r2
e+34  r0 >>= 0x20
e+35  exit
```

* `j < 23` (`1 ≤ |x| < 2^23`): `u = k >> j` (exact: `k`'s low 32 bits are zero) has the
  units bit at bit 33 and the half at bit 32; `u + odd + (2^32 - 1)` carries into bit 33
  exactly above a half, or at a half from an odd units digit `odd`; the bits below 33 are
  dropped and the rest shifted back by `j + 33` (a carry into the exponent field is the
  next power of two);
* `E > 149` (`|x| ≥ 2^23`, `±∞`, NaN): `k`;
* `|x| > 0.5` (`|x|`'s bits `<< 33` above `0x7e00…`): `±1`; else (`|x| ≤ 0.5`): `±0`;

all of it `>> 32`, so `r0` is the f32 zero-extended.

Contract (`rintfSpec`, `Rintf/Spec.lean`): `r0 = roundfResult roundEven r1`, the model's
binary32 `roundToIntegral` to nearest, ties to even (`Ieee754/Binary32/RoundToInt.lean`)
of the low half of `r1`, zero-extended; a NaN operand comes back unchanged, bit for bit.
The function is a leaf with no load or store: empty footprint, no call-depth headroom
needed.

Proof: `rintf_impl` (the bytecode computes `rintfImpl`, `vcgen_tac`) and `rintfImpl_eq`
(`rintfImpl x = roundfResult roundEven x`, by the range lemmas of
`Builtins/Float/RoundIntfMath.lean` and `rif_rint_core` for the rounding), combined by
`Satisfies.mono` into `rintf_verified`.

CU bound 21: the clearing path and `0.5 < |x| < 1` cost 21 each. No vacuity:
`rintf_not_wrong_post` refutes the post with the result plus one for every build;
`rintf_cu_worst` shows that every operand with `1 ≤ |x| < 2^23` takes exactly 21 CUs, so
`rintf_not_cu20` refutes the bound 20 with the operand `1.5` (`program-test`'s `worst_cu`
scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.rintf`): the layer-1 proof runs on the code alone
(`Generated.Code.rintf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Rintf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754 Ieee754.Binary32
open Ieee754.Binary64 (RoundDir roundUp)

/-- The code of `rintf` is a leaf: it stays in its slots and calls nothing. -/
theorem rintf_leaf : Generated.Code.rintf.LeafOk := by leaf_ok

/-- The bytecode of `rintf`, transcribed: each `if` is one of its branches, in order. -/
def rintfImpl (x : BitVec 64) : BitVec 64 :=
  if (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64 then
    (((((x <<< 32) >>> ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) + ((((x <<< 32) >>> ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) >>> 33) &&& 1#64) +
        0xffffffff#64) >>> 33) <<< ((0xb6#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) >>> 32
  else if 0x95#64 < (x >>> 23) &&& 0xff#64 then (x <<< 32) >>> 32
  else if ((x <<< 32) >>> 32) <<< 33 < 0x7e00000000000001#64 then
    ((x <<< 32) &&& 0x8000000000000000#64) >>> 32
  else (((x <<< 32) &&& 0x8000000000000000#64) ||| 0x3f80000000000000#64) >>> 32

/-- `rintfSpec` with the post `r0 = rintfImpl r1`: the bytecode is the transcription. -/
def rintfImplSpec : Spec :=
  { rintfSpec with post := fun s s' => s'.regs 0 = rintfImpl (s.regs 1) }

/-- The bytecode computes `rintfImpl` within 21 CUs. -/
theorem rintf_impl_local : Satisfies Generated.Code.rintf.prog 0 rintfImplSpec := by
  vcgen_tac [rintfImplSpec, rintfSpec, rintfImpl]

theorem rintf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rintf) :
    Satisfies p e rintfImplSpec :=
  rintf_impl_local.at_leaf rintf_leaf h (by pc_free)

/-- The transcription is the spec's result on every register. -/
theorem rintfImpl_eq (x : BitVec 64) : rintfImpl x = roundfResult Binary32.roundEven x := by
  unfold rintfImpl Binary32.roundEven
  have hk := rif_k_toNat x
  have hX := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  by_cases hg : (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64
  · obtain ⟨h1, h2⟩ := (rif_j_lt_iff x).1 hg
    rw [ite_eq_left hg, rif_j_toNat x h1 h2, rif_s_toNat x h1 h2]
    have hroom := rif_room x (by omega)
    have hq := rif_q_mod_two_x x h1 h2
    have hJ := Nat.two_pow_pos (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)
    have hK2 : 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) = 2 * 2 ^ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) := by
      rw [show 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [rif_result_general .nearestEven x h1 h2
      (if 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) ≤ (x.toNat % 2 ^ 32) % 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) +
          (2 ^ (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) - 1 + (x.toNat % 2 ^ 32) / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) % 2) then 1 else 0)
      (by split <;> omega) ?hup]
    · generalize hXd : x.toNat % 2 ^ 32 = X at *
      generalize hEd : X / 2 ^ 23 % 2 ^ 8 = E at *
      obtain ⟨hodd, hcore⟩ := rif_rint_core X (149 - E) (by omega)
      rw [show 149 - E + 1 = 150 - E by omega] at hodd hcore
      have hK23 : 2 ^ (150 - E) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
      -- `u = k >> j`
      have h32 : 2 ^ 32 = 2 ^ (32 - (149 - E)) * 2 ^ (149 - E) := rif_pow_split _ _ (by omega)
      have hu : ((x <<< 32) >>> (149 - E)).toNat = X * 2 ^ (32 - (149 - E)) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hk, h32, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ hJ]
      have hob : (((x <<< 32) >>> (149 - E)) >>> 33 &&& 1#64).toNat = X / 2 ^ (150 - E) % 2 := by
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hu,
          show (1#64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_one,
          hodd]
      -- `u ≤ X · 2^32 < 2^64`: no wrap
      have hule : X * 2 ^ (32 - (149 - E)) ≤ X * 2 ^ 32 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      have hU : X * 2 ^ 32 < 2 ^ 64 := by omega
      have ho2 : X / 2 ^ (150 - E) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hv : ((x <<< 32) >>> (149 - E) + (((x <<< 32) >>> (149 - E)) >>> 33 &&& 1#64) +
          0xffffffff#64).toNat = X * 2 ^ (32 - (149 - E)) + X / 2 ^ (150 - E) % 2 + (2 ^ 32 - 1) := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hu, hob]
        simp only [BitVec.toNat_ofNat]
        generalize X * 2 ^ (32 - (149 - E)) = U at *
        generalize X / 2 ^ (150 - E) % 2 = o at *
        rw [Nat.mod_eq_of_lt (a := U + o) (by omega), Nat.mod_eq_of_lt (by omega)]
      -- the rounded value, shifted back
      have hw : (X + (2 ^ (149 - E) - 1 + X / 2 ^ (150 - E) % 2)) / 2 ^ (150 - E) *
          2 ^ (150 - E) < 2 ^ 32 := by
        have := Nat.div_mul_le_self (X + (2 ^ (149 - E) - 1 + X / 2 ^ (150 - E) % 2))
          (2 ^ (150 - E))
        omega
      have hres : ((((x <<< 32) >>> (149 - E) + (((x <<< 32) >>> (149 - E)) >>> 33 &&& 1#64) +
          0xffffffff#64) >>> 33) <<< (182 - E)).toNat =
          (X + (2 ^ (149 - E) - 1 + X / 2 ^ (150 - E) % 2)) / 2 ^ (150 - E) *
            2 ^ (150 - E) * 2 ^ 32 := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hv,
          hcore, Nat.shiftLeft_eq, show 182 - E = (150 - E) + 32 by omega, Nat.pow_add,
          ← Nat.mul_assoc]
        generalize (X + (2 ^ (149 - E) - 1 + X / 2 ^ (150 - E) % 2)) / 2 ^ (150 - E) *
          2 ^ (150 - E) = W at *
        apply Nat.mod_eq_of_lt
        exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos 32)) (by decide)
      rw [rif_add_clear _ _ _ (by omega)] at hres
      apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ hres, BitVec.toNat_ofNat]
      have := Nat.div_mul_le_self X (2 ^ (150 - E))
      exact (Nat.mod_eq_of_lt (by split <;> omega)).symm
    · simp only [roundUp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      rw [hq]
      generalize (x.toNat % 2 ^ 32) % 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) = r
      generalize (x.toNat % 2 ^ 32) / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) % 2 = o at *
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
      rw [ite_eq_right hb, rif_result_small _ x (by omega)]
      have hf := Nat.mod_lt (x.toNat % 2 ^ 32) (show 0 < 2 ^ 23 by decide)
      have hsh : (((x <<< 32) >>> 32) <<< 33).toNat = (x.toNat % 2 ^ 32) % 2 ^ 31 * 2 ^ 33 := by
        rw [BitVec.toNat_shiftLeft, rif_down _ _ hk, Nat.shiftLeft_eq]
        omega
      have hsplit : (x.toNat % 2 ^ 32) % 2 ^ 31 = x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 * 2 ^ 23 + (x.toNat % 2 ^ 32) % 2 ^ 23 := by omega
      by_cases hc : ((x <<< 32) >>> 32) <<< 33 < 0x7e00000000000001#64
      · -- `|x| ≤ 0.5`: `±0`
        rw [ite_eq_left hc, rif_k_sign]
        rw [BitVec.lt_def, hsh] at hc
        simp only [BitVec.toNat_ofNat] at hc
        have hup : roundUp .nearestEven (decide (2 ^ 31 ≤ (x.toNat % 2 ^ 32))) 0
            (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then (x.toNat % 2 ^ 32) % 2 ^ 23 else 2 ^ 23 + (x.toNat % 2 ^ 32) % 2 ^ 23)
            (2 ^ (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) = false := by
          simp only [roundUp, Nat.zero_mod, show ((0 : Nat) == 1) = false from rfl, Bool.and_false,
            Bool.or_false, decide_eq_false_iff_not, Nat.not_lt]
          split
          · have : 2 ^ 24 ≤ 2 ^ 149 := Nat.pow_le_pow_right (by decide) (by decide)
            omega
          · by_cases hE : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 126
            · rw [hE]; omega
            · have : 2 ^ 25 ≤ 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
        rw [hup]
        by_cases h : 2 ^ 31 ≤ (x.toNat % 2 ^ 32) <;> simp only [h, decide_true, decide_false,
          ite_true, ite_false, Bool.false_eq_true] <;> decide
      · -- `0.5 < |x| < 1`: `±1`
        rw [ite_eq_right hc, rif_k_sign_one]
        rw [BitVec.lt_def, hsh] at hc
        simp only [BitVec.toNat_ofNat] at hc
        have hE : x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 126 := by omega
        have hup : roundUp .nearestEven (decide (2 ^ 31 ≤ (x.toNat % 2 ^ 32))) 0
            (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then (x.toNat % 2 ^ 32) % 2 ^ 23 else 2 ^ 23 + (x.toNat % 2 ^ 32) % 2 ^ 23)
            (2 ^ (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) = true := by
          simp only [roundUp, hE, Bool.or_eq_true, decide_eq_true_eq]
          left
          simp only [Nat.reduceEqDiff, ite_false]
          omega
        rw [hup]
        by_cases h : 2 ^ 31 ≤ (x.toNat % 2 ^ 32) <;> simp only [h, decide_true, decide_false,
          ite_true, ite_false, Bool.false_eq_true]

/-- `rintfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem rintfSpec_feasible (p : Program) (e : Nat) : rintfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `rintf`, the same for every build: `rintfSpec` without its bound
(`Builtins/Correct.lean`). -/
def rintfSem : SemSpec := rintfSpec.sem

/-- `rintf` meets `rintfSpec`: `rintf_impl` and `rintfImpl_eq`. -/
theorem rintf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rintf) :
    Verified p e (rintfSem.withBound rintfSpec.cuBound) :=
  show Verified p e rintfSpec from {
  sat := (rintf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [rintfImplSpec, rintfSpec] at h ⊢; rw [h, rintfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := rintfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `rintf` must meet `rintfSem`: this one does (within the harness
bound). -/
theorem rintf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rintf) :
    Correct p e rintfSem :=
  (rintf_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `1 ≤ |x| < 2^23`: exactly 21 CUs, the longest path (the conditions are the bytecode's branch
tests). -/
def rintfCuSpec : Spec :=
  { rintfSpec with
    pre := fun s => 21 ≤ s.cu ∧ 0x95#64 - ((s.regs 1 >>> 23) &&& 0xff#64) < 0x17#64
    post := fun s s' => s'.cu + 21 = s.cu }

theorem rintf_cu_worst_local : Satisfies Generated.Code.rintf.prog 0 rintfCuSpec := by
  vcgen_tac [rintfCuSpec, rintfSpec]

theorem rintf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rintf) :
    Satisfies p e rintfCuSpec :=
  rintf_cu_worst_local.at_leaf rintf_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `1.5` (`0x3fc00000`), 21 CUs. -/
def rintfWitnessAt (e : Nat) : State := argState e 21 0x3fc00000#64 0 0 0

/-- The result plus one. -/
def rintfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = roundfResult Binary32.roundEven (s.regs 1) + 1

theorem rintf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rintf) :
    ¬ Correct p e { rintfSem with post := rintfPostPlusOne } :=
  have hp : rintfSpec.pre (rintfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := rintfSpec) (rintf_verified_at p e h).sat (rintf_verified_at p e h).cuIndep
    (rintfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [rintfSpec, rintfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem rintf_not_cu20_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rintf) :
    ¬ Satisfies p e { rintfSpec with cuBound := fun _ => 20 } :=
  (rintf_cu_worst_at p e h).refute_cu (rintfWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
