import Sbpf.VcgenTac
import Builtins.Generated.Code.Ceilf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Ceilf.Spec
import Builtins.Correct
import Builtins.Float.RoundIntfMath

/-!
# `ceilf`: f32 round toward `+∞` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the f32 operand in
the low half of `r1` (the high half may hold anything), the result in `r0`, zero-extended;
the wrapper reaches it through `callx` (the call site `Generated/Entries.lean` records).
`ceilf` is the libm symbol codegen calls for `f32::ceil` (`docs/libcalls.md`); source
`src/float/ceilf.rs`.

The bytecode (`Builtins.Generated.Code.ceilf`, slot `e + k` of a program that holds it from
slot `e`; an `lddw` takes two slots), with `k = x << 32` (the low half on top), `E = (x >> 23) & 0xff` the
biased exponent of the low half and `j = 0x95 - E` (`149 - E`, wrapping, so `j < 23` is
`127 ≤ E ≤ 149`):

```
e+0   r2 = r1
e+1   r2 <<= 0x20                  ; k
e+2   r1 >>= 0x17
e+3   r1 &= 0xff                   ; E
e+4   r3 = 0x95
e+5   r3 -= r1                     ; j
e+6   r4 = 0x17
e+7   if r4 > r3 goto +0xa         ; j < 23: e+18
e+8   r0 = r2
e+9   if r1 > 0x95 goto +0x12      ; E > 149: k
e+10  r0 = 0x3f80000000000000 ll   ; 1.0 on top
e+12  if r2 s> 0x0 goto +0xf       ; x > 0: 1
e+13  r1 = -0x8000000000000000 ll
e+15  r2 &= r1
e+16  r0 = r2                      ; k & 2^63: ±0
e+17  goto +0xa
e+18  r1 = -0x200000000 ll
e+20  r1 <<= r3                    ; mask = -2 << 32 << j
e+21  r0 = r1
e+22  r0 &= r2                     ; t = mask & k
e+23  r3 = 0x0
e+24  if r3 s> r2 goto +0x3
e+25  if r2 != r0 goto +0x1
e+26  goto +0x1
e+27  r0 -= r1                     ; t + 2^(j+33)
e+28  r0 >>= 0x20
e+29  exit
```

* `j < 23` (`1 ≤ |x| < 2^23`): `t = mask &&& k`, the fraction cleared; for a positive `x`
  with a nonzero fraction (`t ≠ k`) one unit more, `t - mask` (`t + 2^(j+33)`; a carry
  into the exponent field is the next power of two);
* `E > 149` (`|x| ≥ 2^23`, `±∞`, NaN): `k`;
* else (`|x| < 1`): `1` for `x > 0` (`k > 0` as a signed number), else `k &&& 2^63`
  (`+0`, or `-0` for `x ≤ -0`);

all of it `>> 32`, so `r0` is the f32 zero-extended.

Contract (`ceilfSpec`, `Ceilf/Spec.lean`): `r0 = roundfResult ceil r1`, the model's
binary32 `roundToIntegral` toward `+∞` (`Ieee754/Binary32/RoundToInt.lean`) of the low half
of `r1`, zero-extended; a NaN operand comes back unchanged, bit for bit. The function is a
leaf with no load or store: empty footprint, no call-depth headroom needed.

Proof: `ceilf_impl` (the bytecode computes `ceilfImpl`, `vcgen_tac`) and `ceilfImpl_eq`
(`ceilfImpl x = roundfResult ceil x`, by the range lemmas of
`Builtins/Float/RoundIntfMath.lean`), combined by `Satisfies.mono` into `ceilf_verified`.

CU bound 18: the longest paths are a positive `x` with a fraction (`1 < x < 2^23`) and
`x ≤ 0` with `|x| < 1`, 18 CUs each. No vacuity: `ceilf_not_wrong_post` refutes the post
with the result plus one for every build; `ceilf_cu_worst` shows that every positive
operand of the clearing path with a nonzero fraction takes exactly 18 CUs, so
`ceilf_not_cu17` refutes the bound 17 with the operand `1.5` (`program-test`'s `worst_cu`
scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.ceilf`): the layer-1 proof runs on the code alone
(`Generated.Code.ceilf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Ceilf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754 Ieee754.Binary32
open Ieee754.Binary64 (RoundDir roundUp)

/-- The code of `ceilf` is a leaf: it stays in its slots and calls nothing. -/
theorem ceilf_leaf : Generated.Code.ceilf.LeafOk := by leaf_ok

/-- The bytecode of `ceilf`, transcribed: each `if` is one of its branches, in order. -/
def ceilfImpl (x : BitVec 64) : BitVec 64 :=
  if (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64 then
    if (x <<< 32).slt 0#64 then
      ((0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) &&& (x <<< 32)) >>> 32
    else if (0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) &&& (x <<< 32) = x <<< 32 then
      (x <<< 32) >>> 32
    else (((0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) &&& (x <<< 32)) -
      (0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64))) >>> 32
  else if 0x95#64 < (x >>> 23) &&& 0xff#64 then (x <<< 32) >>> 32
  else if (0#64).slt (x <<< 32) then 0x3f800000#64
  else ((x <<< 32) &&& 0x8000000000000000#64) >>> 32

/-- `ceilfSpec` with the post `r0 = ceilfImpl r1`: the bytecode is the transcription. -/
def ceilfImplSpec : Spec :=
  { ceilfSpec with post := fun s s' => s'.regs 0 = ceilfImpl (s.regs 1) }

/-- The bytecode computes `ceilfImpl` within 18 CUs. -/
theorem ceilf_impl_local : Satisfies Generated.Code.ceilf.prog 0 ceilfImplSpec := by
  vcgen_tac [ceilfImplSpec, ceilfSpec, ceilfImpl]

theorem ceilf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceilf) :
    Satisfies p e ceilfImplSpec :=
  ceilf_impl_local.at_leaf ceilf_leaf h (by pc_free)

/-- The transcription is the spec's result on every register. -/
theorem ceilfImpl_eq (x : BitVec 64) : ceilfImpl x = roundfResult Binary32.ceil x := by
  unfold ceilfImpl Binary32.ceil
  have hk := rif_k_toNat x
  have hX := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  by_cases hg : (0x95#64 - ((x >>> 23) &&& 0xff#64)) < 0x17#64
  · obtain ⟨h1, h2⟩ := (rif_j_lt_iff x).1 hg
    rw [ite_eq_left hg, rif_j_toNat x h1 h2]
    have hroom := rif_room x (by omega)
    have ht := rif_clear_k x (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) (by omega)
    have hsub := rif_sub_mask ((0xfffffffe00000000#64 <<< (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) &&& (x <<< 32))
      (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) (by omega)
    rw [show 149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 + 1 = 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 by omega] at ht
    rw [show 149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 + 33 = (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) + 32 by omega] at hsub
    have hKpos := Nat.two_pow_pos (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)
    have hK23 : 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := Nat.div_mul_le_self (x.toNat % 2 ^ 32) (2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8))
    have hkd := Nat.div_add_mod' (x.toNat % 2 ^ 32) (2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8))
    by_cases hs : (x <<< 32).slt 0#64
    · -- `x < 0`: truncate
      have hsX : 2 ^ 31 ≤ x.toNat % 2 ^ 32 := by rw [slt_zero, hk] at hs; simp at hs; omega
      rw [ite_eq_left hs, rif_result_general .up x h1 h2 0 (by omega) (by simp [roundUp, hsX])]
      apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ ht, BitVec.toNat_ofNat]
      omega
    · have hsX : ¬ 2 ^ 31 ≤ x.toNat % 2 ^ 32 := by rw [slt_zero, hk] at hs; simp at hs; omega
      rw [ite_eq_right hs]
      by_cases hr : x.toNat % 2 ^ 32 % 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) = 0
      · -- an integer already
        have hteq : (0xfffffffe00000000#64 <<< (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) &&& (x <<< 32) = x <<< 32 := by
          apply BitVec.eq_of_toNat_eq; rw [ht, hk]; omega
        rw [ite_eq_left hteq, rif_result_general .up x h1 h2 0 (by omega)
          (by simp [roundUp, hsX, hr])]
        apply BitVec.eq_of_toNat_eq
        rw [rif_down _ _ hk, BitVec.toNat_ofNat]
        omega
      · -- a fraction: one unit more
        have hteq : ¬ (0xfffffffe00000000#64 <<< (149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) &&& (x <<< 32) = x <<< 32 := by
          intro h; have := congrArg BitVec.toNat h; rw [ht, hk] at this
          have : x.toNat % 2 ^ 32 / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) * 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) = x.toNat % 2 ^ 32 :=
            Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 32) this
          omega
        rw [ite_eq_right hteq, rif_result_general .up x h1 h2 1 (by omega)
          (by simp [roundUp, hsX, hr])]
        apply BitVec.eq_of_toNat_eq
        rw [ht, Nat.pow_add 2 (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) 32, ← Nat.add_mul,
          Nat.mod_eq_of_lt (a := ((x.toNat % 2 ^ 32) / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) * 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) +
            2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) * 2 ^ 32) (by
            have : (x.toNat % 2 ^ 32 / 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) * 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8) + 2 ^ (150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) * 2 ^ 32 <
                2 ^ 32 * 2 ^ 32 :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos 32)
            omega)] at hsub
        rw [rif_down _ _ hsub, BitVec.toNat_ofNat]
        omega
  · rw [ite_eq_right hg]
    by_cases hb : 0x95#64 < (x >>> 23) &&& 0xff#64
    · rw [ite_eq_left hb, rif_result_big _ x ((rif_e_gt_iff x).1 hb)]
      apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ hk, BitVec.toNat_ofNat]
      omega
    · have h1 := mt (rif_j_lt_iff x).2 hg
      have h2 := mt (rif_e_gt_iff x).2 hb
      rw [ite_eq_right hb, rif_result_small _ x (by omega)]
      by_cases hp : (0#64).slt (x <<< 32)
      · -- `0 < x < 1`: `1`
        have hpX : 0 < x.toNat % 2 ^ 32 ∧ x.toNat % 2 ^ 32 < 2 ^ 31 := by rw [zero_slt, hk] at hp; simp at hp; omega
        rw [ite_eq_left hp]
        have hup : roundUp .up (decide (2 ^ 31 ≤ x.toNat % 2 ^ 32)) 0
            (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then x.toNat % 2 ^ 32 % 2 ^ 23 else 2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 23)
            (2 ^ (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) = true := by
          simp only [roundUp, show ¬ 2 ^ 31 ≤ x.toNat % 2 ^ 32 by omega, decide_false, Bool.not_false,
            Bool.true_and, bne_iff_ne, ne_eq]
          split <;> omega
        rw [hup]
        simp only [ite_true, show ¬ 2 ^ 31 ≤ x.toNat % 2 ^ 32 by omega, decide_false,
          Bool.false_eq_true, ite_false]
      · -- `x ≤ 0`: `±0`
        have hpX : x.toNat % 2 ^ 32 = 0 ∨ 2 ^ 31 ≤ x.toNat % 2 ^ 32 := by rw [zero_slt, hk] at hp; simp at hp; omega
        rw [ite_eq_right hp, rif_k_sign]
        have hup : roundUp .up (decide (2 ^ 31 ≤ x.toNat % 2 ^ 32)) 0
            (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then x.toNat % 2 ^ 32 % 2 ^ 23 else 2 ^ 23 + x.toNat % 2 ^ 32 % 2 ^ 23)
            (2 ^ (if x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = 0 then 149 else 150 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8)) = false := by
          rcases hpX with h0 | hn
          · simp only [roundUp, h0]; simp
          · simp only [roundUp, hn, decide_true, Bool.not_true, Bool.false_and]
        rw [hup]
        simp only [Bool.false_eq_true, ite_false]
        by_cases h : 2 ^ 31 ≤ x.toNat % 2 ^ 32 <;> simp only [h, decide_true, decide_false,
          ite_true, ite_false, Bool.false_eq_true] <;> decide

/-- `ceilfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem ceilfSpec_feasible (p : Program) (e : Nat) : ceilfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `ceilf`, the same for every build: `ceilfSpec` without its bound
(`Builtins/Correct.lean`). -/
def ceilfSem : SemSpec := ceilfSpec.sem

/-- `ceilf` meets `ceilfSpec`: `ceilf_impl` and `ceilfImpl_eq`. -/
theorem ceilf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceilf) :
    Verified p e (ceilfSem.withBound ceilfSpec.cuBound) :=
  show Verified p e ceilfSpec from {
  sat := (ceilf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [ceilfImplSpec, ceilfSpec] at h ⊢; rw [h, ceilfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := ceilfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `ceilf` must meet `ceilfSem`: this one does (within the harness
bound). -/
theorem ceilf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceilf) :
    Correct p e ceilfSem :=
  (ceilf_verified_at p e h).correct

/-! ## No vacuity -/

/-- The positive operands of the clearing path with a fraction (`1 < x < 2^23`): exactly 18 CUs, the longest path (the conditions are the bytecode's branch
tests). -/
def ceilfCuSpec : Spec :=
  { ceilfSpec with
    pre := fun s => 18 ≤ s.cu ∧ 0x95#64 - ((s.regs 1 >>> 23) &&& 0xff#64) < 0x17#64 ∧ ¬ (s.regs 1 <<< 32).slt 0#64 ∧
      ¬ (0xfffffffe00000000#64 <<< ((0x95#64 - ((s.regs 1 >>> 23) &&& 0xff#64)).toNat % 64)) &&&
        (s.regs 1 <<< 32) = s.regs 1 <<< 32
    post := fun s s' => s'.cu + 18 = s.cu }

theorem ceilf_cu_worst_local : Satisfies Generated.Code.ceilf.prog 0 ceilfCuSpec := by
  vcgen_tac [ceilfCuSpec, ceilfSpec]

theorem ceilf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceilf) :
    Satisfies p e ceilfCuSpec :=
  ceilf_cu_worst_local.at_leaf ceilf_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `1.5` (`0x3fc00000`), 18 CUs. -/
def ceilfWitnessAt (e : Nat) : State := argState e 18 0x3fc00000#64 0 0 0

/-- The result plus one. -/
def ceilfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = roundfResult Binary32.ceil (s.regs 1) + 1

theorem ceilf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceilf) :
    ¬ Correct p e { ceilfSem with post := ceilfPostPlusOne } :=
  have hp : ceilfSpec.pre (ceilfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := ceilfSpec) (ceilf_verified_at p e h).sat (ceilf_verified_at p e h).cuIndep
    (ceilfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [ceilfSpec, ceilfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem ceilf_not_cu17_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceilf) :
    ¬ Satisfies p e { ceilfSpec with cuBound := fun _ => 17 } :=
  (ceilf_cu_worst_at p e h).refute_cu (ceilfWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
