import Sbpf.VcgenTac
import Builtins.Generated.Code.Floorf
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Floorf.Spec
import Builtins.Correct
import Builtins.Float.RoundIntfMath

/-!
# `floorf`: f32 round toward `-∞` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the f32 operand in
the low half of `r1` (the high half may hold anything), the result in `r0`, zero-extended;
the wrapper reaches it through `callx` (the call site `Generated/Entries.lean` records).
`floorf` is the libm symbol codegen calls for `f32::floor` (`docs/libcalls.md`); source
`src/float/floorf.rs`.

The bytecode (`Builtins.Generated.Code.floorf`, slot `e + k` of a program that holds it from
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
e+7   if r4 > r3 goto +0xb         ; j < 23: e+19
e+8   r0 = r2
e+9   if r1 > 0x95 goto +0x12      ; E > 149: k
e+10  r0 = 0x0
e+11  if r2 s> -0x1 goto +0x10     ; x ≥ +0: +0
e+12  r1 = -0x7fffffff00000000 ll
e+14  r0 = r2
e+15  if r1 s> r2 goto +0xc        ; -0: k
e+16  r0 = -0x4080000000000000 ll  ; -1.0 on top
e+18  goto +0x9
e+19  r1 = -0x200000000 ll
e+21  r1 <<= r3                    ; mask = -2 << 32 << j
e+22  r0 = r1
e+23  r0 &= r2                     ; t = mask & k
e+24  if r2 s> -0x1 goto +0x3
e+25  if r2 != r0 goto +0x1
e+26  goto +0x1
e+27  r0 -= r1                     ; t + 2^(j+33)
e+28  r0 >>= 0x20
e+29  exit
```

* `j < 23` (`1 ≤ |x| < 2^23`): `t = mask &&& k`, the fraction cleared; for a negative `x`
  with a nonzero fraction (`t ≠ k`) one unit more in magnitude, `t - mask`
  (`t + 2^(j+33)`; a carry into the exponent field is the next power of two);
* `E > 149` (`|x| ≥ 2^23`, `±∞`, NaN): `k`;
* else (`|x| < 1`): `+0` for `x ≥ +0`, `k` for `-0` (the one negative `k` below
  `0x8000000100000000` as a signed number), else `-1`;

all of it `>> 32`, so `r0` is the f32 zero-extended.

Contract (`floorfSpec`, `Floorf/Spec.lean`): `r0 = roundfResult floor r1`, the model's
binary32 `roundToIntegral` in this direction (`Ieee754/Binary32/RoundToInt.lean`) of the
low half of `r1`, zero-extended, and a NaN operand comes back unchanged, bit for bit (a
signaling NaN is not quieted). Signed zeros are exact. The function is a leaf with no load
or store: empty footprint, no call-depth headroom needed.

Proof, in two layers:

1. `floorf_impl`: the bytecode computes `floorfImpl`, a `BitVec 64` transcription whose
   `if`s are its branches (`vcgen_tac`).
2. `floorfImpl_eq`: `floorfImpl x = roundfResult floor x` for every register, by the
   range lemmas of `Builtins/Float/RoundIntfMath.lean` (`rif_keepNaN_general`,
   `rif_keepNaN_small`, `rif_keepNaN_big`) and the bit-level ones (`rif_clear_k`,
   `rif_sub_mask`, …).

`Satisfies.mono` combines them into `floorf_verified`.

CU bound 19: the longest path is `x < 0` with `|x| < 1`, not `-0`, 19 CUs; the clearing
path costs 17 at most. No vacuity (`Sbpf/NoVacuity.lean`): `floorf_not_wrong_post` refutes
the post with the result plus one for every build; `floorf_cu_worst` shows that every
operand on that path takes exactly 19 CUs, so `floorf_not_cu18` refutes the bound 18 with
the operand `-0.25` (`program-test`'s `worst_cu` scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.floorf`): the layer-1 proof runs on the code alone
(`Generated.Code.floorf.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Floorf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754 Ieee754.Binary32
open Ieee754.Binary64 (RoundDir roundUp)

/-- The code of `floorf` is a leaf: it stays in its slots and calls nothing. -/
theorem floorf_leaf : Generated.Code.floorf.LeafOk := by leaf_ok

/-- The bytecode of `floorf`, transcribed: each `if` is one of its branches, in order. -/
def floorfImpl (x : BitVec 64) : BitVec 64 :=
  if 0x95#64 - ((x >>> 23) &&& 0xff#64) < 0x17#64 then
    if (0xffffffffffffffff#64).slt (x <<< 32) then
      ((0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) &&& (x <<< 32)) >>> 32
    else if (0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) &&& (x <<< 32) = x <<< 32 then
      (x <<< 32) >>> 32
    else (((0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64)) &&& (x <<< 32)) -
      (0xfffffffe00000000#64 <<< ((0x95#64 - ((x >>> 23) &&& 0xff#64)).toNat % 64))) >>> 32
  else if 0x95#64 < (x >>> 23) &&& 0xff#64 then (x <<< 32) >>> 32
  else if (0xffffffffffffffff#64).slt (x <<< 32) then 0#64
  else if (x <<< 32).slt 0x8000000100000000#64 then (x <<< 32) >>> 32
  else 0xbf800000#64

/-- `floorfSpec` with the post `r0 = floorfImpl r1`: the bytecode is the transcription. -/
def floorfImplSpec : Spec :=
  { floorfSpec with post := fun s s' => s'.regs 0 = floorfImpl (s.regs 1) }

/-- The bytecode computes `floorfImpl` within 19 CUs. -/
theorem floorf_impl_local : Satisfies Generated.Code.floorf.prog 0 floorfImplSpec := by
  vcgen_tac [floorfImplSpec, floorfSpec, floorfImpl]

theorem floorf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floorf) :
    Satisfies p e floorfImplSpec :=
  floorf_impl_local.at_leaf floorf_leaf h (by pc_free)

/-- The transcription is the spec's result on every register. -/
theorem floorfImpl_eq (x : BitVec 64) : floorfImpl x = roundfResult Binary32.floor x := by
  unfold floorfImpl roundfResult Binary32.floor
  have hy := rif_f32_toNat x
  have hX := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  have hk := rif_k_toNat x
  by_cases hg : 0x95#64 - ((x >>> 23) &&& 0xff#64) < 0x17#64
  · obtain ⟨h1, h2⟩ := (rif_j_lt_iff x).1 hg
    rw [ite_eq_left hg, rif_j_toNat x h1 h2]
    have hroom := rif_room x (by omega)
    generalize hJ : 149 - x.toNat % 2 ^ 32 / 2 ^ 23 % 2 ^ 8 = J
    have hJ31 : J < 31 := by omega
    have ht := rif_clear_k x J hJ31
    have hsub := rif_sub_mask ((0xfffffffe00000000#64 <<< J) &&& (x <<< 32)) J hJ31
    rw [← hy] at h1 h2 hroom hX hk hJ ht
    generalize f32Arg x = y at *
    generalize hK : 150 - y.toNat / 2 ^ 23 % 2 ^ 8 = K at *
    have hJK : J + 1 = K := by omega
    rw [hJK] at ht
    rw [show J + 33 = K + 32 by omega] at hsub
    have hle := Nat.div_mul_le_self y.toNat (2 ^ K)
    have hkd := Nat.div_add_mod' y.toNat (2 ^ K)
    have hKpos := Nat.two_pow_pos K
    have hK23 : 2 ^ K ≤ 2 ^ 23 := Nat.pow_le_pow_right (by decide) (by omega)
    by_cases hs : (0xffffffffffffffff#64).slt (x <<< 32)
    · -- `x ≥ +0`: truncate
      rw [slt_neg_one, hk] at hs
      have hs' : sign y = false := by unfold sign; simp at hs ⊢; omega
      rw [ite_eq_left (by rw [slt_neg_one, hk]; exact hs),
        rif_keepNaN_general .down y h1 h2 0 (by omega) (by simp [roundUp, hs']), hK,
        rif_ofNat_setWidth _ (by omega)]
      apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ ht, BitVec.toNat_ofNat]
      omega
    · have hs' : sign y = true := by
        rw [slt_neg_one, hk] at hs; unfold sign; simp at hs ⊢; omega
      rw [ite_eq_right hs]
      by_cases hr : y.toNat % 2 ^ K = 0
      · -- an integer already
        have hteq : (0xfffffffe00000000#64 <<< J) &&& (x <<< 32) = x <<< 32 := by
          apply BitVec.eq_of_toNat_eq; rw [ht, hk]; omega
        rw [ite_eq_left hteq, rif_keepNaN_general .down y h1 h2 0 (by omega)
          (by simp [roundUp, hs', hK, hr]), hK, rif_ofNat_setWidth _ (by omega)]
        apply BitVec.eq_of_toNat_eq
        rw [rif_down _ _ hk, BitVec.toNat_ofNat]
        omega
      · -- a fraction: one unit more in magnitude
        have hteq : ¬ (0xfffffffe00000000#64 <<< J) &&& (x <<< 32) = x <<< 32 := by
          intro h; have := congrArg BitVec.toNat h; rw [ht, hk] at this
          have : y.toNat / 2 ^ K * 2 ^ K = y.toNat := Nat.eq_of_mul_eq_mul_right
            (Nat.two_pow_pos 32) this
          omega
        rw [ite_eq_right hteq, rif_keepNaN_general .down y h1 h2 1 (by omega)
          (by simp [roundUp, hs', hK, hr]), hK, rif_ofNat_setWidth _ (by omega)]
        apply BitVec.eq_of_toNat_eq
        rw [ht, Nat.pow_add, ← Nat.add_mul, Nat.mod_eq_of_lt (by
            have : (y.toNat / 2 ^ K * 2 ^ K + 2 ^ K) * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos 32)
            omega)] at hsub
        rw [rif_down _ _ hsub, BitVec.toNat_ofNat]
        omega
  · rw [ite_eq_right hg]
    by_cases hb : 0x95#64 < (x >>> 23) &&& 0xff#64
    · have hE := (rif_e_gt_iff x).1 hb
      rw [← hy] at hE
      rw [ite_eq_left hb, rif_keepNaN_big _ _ hE]
      apply BitVec.eq_of_toNat_eq
      rw [rif_down _ _ hk, BitVec.toNat_setWidth, hy]
      omega
    · have h1 := mt (rif_j_lt_iff x).2 hg
      have h2 := mt (rif_e_gt_iff x).2 hb
      rw [ite_eq_right hb]
      rw [← hy] at h1 h2
      rw [rif_keepNaN_small _ _ (by omega)]
      have hsplit := rif_toNat_split (f32Arg x)
      by_cases hc : (0xffffffffffffffff#64).slt (x <<< 32)
      · -- `+0 ≤ x < 1`: `+0`
        rw [ite_eq_left hc]
        rw [slt_neg_one, hk] at hc
        have hs' : sign (f32Arg x) = false := by unfold sign; simp at hc ⊢; omega
        simp only [roundUp, hs', Bool.false_and, Bool.false_eq_true, ite_false]
        decide
      · rw [ite_eq_right hc]
        rw [slt_neg_one, hk] at hc
        simp at hc
        have hs' : sign (f32Arg x) = true := by unfold sign; simp; omega
        by_cases hz : (x <<< 32).slt 0x8000000100000000#64
        · -- `-0`
          rw [ite_eq_left hz]
          rw [rif_slt_negzero, hk] at hz
          simp at hz
          have h0 : (f32Arg x).toNat = 2 ^ 31 := by omega
          have hup : roundUp .down (sign (f32Arg x)) 0
              (if (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8 = 0 then (f32Arg x).toNat % 2 ^ 23
                else 2 ^ 23 + (f32Arg x).toNat % 2 ^ 23)
              (2 ^ (if (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8 = 0 then 149
                else 150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8)) = false := by
            simp only [roundUp, hs', h0, Bool.true_and]; decide
          simp only [hup, Bool.false_eq_true, ite_false]
          apply BitVec.eq_of_toNat_eq
          rw [rif_down _ _ hk, BitVec.toNat_setWidth, hs']
          unfold zeroBits signBit
          simp only [ite_true, BitVec.toNat_ofNat]
          omega
        · -- negative and nonzero: `-1`
          rw [ite_eq_right hz]
          rw [rif_slt_negzero, hk] at hz
          simp at hz
          have hup : roundUp .down (sign (f32Arg x)) 0
              (if (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8 = 0 then (f32Arg x).toNat % 2 ^ 23
                else 2 ^ 23 + (f32Arg x).toNat % 2 ^ 23)
              (2 ^ (if (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8 = 0 then 149
                else 150 - (f32Arg x).toNat / 2 ^ 23 % 2 ^ 8)) = true := by
            simp only [roundUp, hs', Bool.true_and, bne_iff_ne, ne_eq]
            split <;> omega
          simp only [hs'] at hup ⊢
          simp only [hup, ite_true, rif_roundExact_one]
          decide

/-- `floorfSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem floorfSpec_feasible (p : Program) (e : Nat) : floorfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `floorf`, the same for every build: `floorfSpec` without its bound
(`Builtins/Correct.lean`). -/
def floorfSem : SemSpec := floorfSpec.sem

/-- `floorf` meets `floorfSpec`: `floorf_impl` and `floorfImpl_eq`. -/
theorem floorf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floorf) :
    Verified p e (floorfSem.withBound floorfSpec.cuBound) :=
  show Verified p e floorfSpec from {
  sat := (floorf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [floorfImplSpec, floorfSpec] at h ⊢; rw [h, floorfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floorfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `floorf` must meet `floorfSem`: this one does (within the harness
bound). -/
theorem floorf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floorf) :
    Correct p e floorfSem :=
  (floorf_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `x < 0`, `|x| < 1` and `x ≠ -0`: exactly 19 CUs, the longest path
(the conditions are the bytecode's branch tests). -/
def floorfCuSpec : Spec :=
  { floorfSpec with
    pre := fun s => 19 ≤ s.cu ∧ ¬ 0x95#64 - ((s.regs 1 >>> 23) &&& 0xff#64) < 0x17#64 ∧
      ¬ 0x95#64 < ((s.regs 1 >>> 23) &&& 0xff#64) ∧
      ¬ (0xffffffffffffffff#64).slt (s.regs 1 <<< 32) ∧
      ¬ (s.regs 1 <<< 32).slt 0x8000000100000000#64
    post := fun s s' => s'.cu + 19 = s.cu }

theorem floorf_cu_worst_local : Satisfies Generated.Code.floorf.prog 0 floorfCuSpec := by
  vcgen_tac [floorfCuSpec, floorfSpec]

theorem floorf_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floorf) :
    Satisfies p e floorfCuSpec :=
  floorf_cu_worst_local.at_leaf floorf_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `-0.25` (`0xbe800000`), 19 CUs. -/
def floorfWitnessAt (e : Nat) : State := argState e 19 0xbe800000#64 0 0 0

/-- The result plus one. -/
def floorfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = roundfResult Binary32.floor (s.regs 1) + 1

theorem floorf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floorf) :
    ¬ Correct p e { floorfSem with post := floorfPostPlusOne } :=
  have hp : floorfSpec.pre (floorfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floorfSpec) (floorf_verified_at p e h).sat (floorf_verified_at p e h).cuIndep
    (floorfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [floorfSpec, floorfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem floorf_not_cu18_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floorf) :
    ¬ Satisfies p e { floorfSpec with cuBound := fun _ => 18 } :=
  (floorf_cu_worst_at p e h).refute_cu (floorfWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
