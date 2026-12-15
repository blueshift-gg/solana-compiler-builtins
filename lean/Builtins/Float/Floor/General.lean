import Sbpf.VcgenTac
import Builtins.Generated.Code.Floor
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Floor.Spec
import Builtins.Correct
import Builtins.Float.RoundIntMath

/-!
# `floor`: f64 round toward `-∞` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the operand's
IEEE-754 bit pattern in `r1`, the result's in `r0`; the wrapper reaches it through
`callx` (the call site `Generated/Entries.lean` records). `floor` is the libm symbol
codegen calls for `f64::floor` (`docs/libcalls.md`); source `src/float/floor.rs`.

The bytecode (`Builtins.Generated.Code.floor`, slot `e + k` of a program that holds it from
slot `e`; an `lddw` takes two slots), with `E = (x >> 52) & 0x7ff` the biased exponent and `j = 0x432 - E`
(`1074 - E`, wrapping, so `j < 52` is `1023 ≤ E ≤ 1074`):

```
e+0   r2 = r1
e+1   r2 >>= 0x34
e+2   r2 &= 0x7ff
e+3   r3 = 0x432
e+4   r3 -= r2
e+5   r4 = 0x34
e+6   if r4 > r3 goto +0xa
e+7   r0 = r1
e+8   if r2 > 0x432 goto +0x10
e+9   r2 = -0x8000000000000000 ll
e+11  r0 = -0x4010000000000000 ll
e+13  if r1 > r2 goto +0xb
e+14  r1 &= r2
e+15  r0 = r1
e+16  goto +0x8
e+17  r2 = -0x2
e+18  r2 <<= r3
e+19  r0 = r2
e+20  r0 &= r1
e+21  if r1 s> -0x1 goto +0x3
e+22  if r0 != r1 goto +0x1
e+23  goto +0x1
e+24  r0 -= r2
e+25  exit
```

* `j < 52` (`1 ≤ |x| < 2^52`): `t = (-2 << j) &&& x`, the fraction cleared; for a negative
  `x` with a nonzero fraction (`t ≠ x`) one unit more in magnitude, `t - (-2 << j)`
  (`t + 2^(j+1)`; a carry into the exponent field is the next power of two);
* `E > 1074` (`|x| ≥ 2^52`, `±∞`, NaN): `x`;
* else (`|x| < 1`): `-1` if `x > 2^63` as bits (negative and nonzero), else `x &&& 2^63`
  (`+0`, or `-0` for `-0`).

Contract (`floorSpec`, `Floor/Spec.lean`): `r0 = keepNaN floor r1`, the model's
`roundToIntegral` in this direction (`Ieee754/Binary64/RoundToInt.lean`), and a NaN
operand comes back unchanged, bit for bit (a signaling NaN is not quieted). Signed zeros
are exact: a result that is zero has the sign of the operand. The function is a leaf
with no load or store: empty footprint, no call-depth headroom needed.

Proof, in two layers:

1. `floor_impl`: the bytecode computes `floorImpl`, a `BitVec 64` transcription whose
   `if`s are its branches (`vcgen_tac`).
2. `floorImpl_eq`: `floorImpl x = keepNaN floor x` for every bit pattern, by the
   range lemmas of `Builtins/Float/RoundIntMath.lean` (`keepNaN_general`,
   `keepNaN_small`, `keepNaN_big`) and the bit-level ones (`and_mask`, `sub_mask`, …).

`Satisfies.mono` combines them into `floor_verified_at`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.floor`): the layer-1 proof runs on the code alone (`Generated.Code.floor.prog`, from
slot 0) and moves to `p` by `Satisfies.at_leaf`. `Builtins/Float/Floor.lean` states them for the
harness at its entry.

CU bound 16: the longest path is `+0 ≤ x < 1` (`|x| < 1`, the `±0` side), 16 CUs; the clearing path
costs 15 at most. No vacuity (`Sbpf/NoVacuity.lean`): `floor_not_wrong_post`
refutes the post with the result plus one for every build; `floor_cu_worst` shows that
every operand with `+0 ≤ x < 1` takes exactly 16 CUs, so `floor_not_cu15` refutes the bound
15 with the operand `0.25` (`program-test`'s `worst_cu` scenario).
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The bytecode of `floor`, transcribed: each `if` is one of its branches, in order. -/
def floorImpl (x : BitVec 64) : BitVec 64 :=
  if 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64 then
    if (0xffffffffffffffff#64).slt x then
      (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) &&& x
    else if (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) &&& x = x then x
    else ((0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) &&& x) -
      (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64))
  else if 0x432#64 < (x >>> 52) &&& 0x7ff#64 then x
  else if 0x8000000000000000#64 < x then 0xbff0000000000000#64
  else x &&& 0x8000000000000000#64

/-- `floorSpec` with the post `r0 = floorImpl r1`: the bytecode is the transcription. -/
def floorImplSpec : Spec :=
  { floorSpec with post := fun s s' => s'.regs 0 = floorImpl (s.regs 1) }

/-- The code of `floor` is a leaf: it stays in its slots and calls nothing. -/
theorem floor_leaf : Generated.Code.floor.LeafOk := by leaf_ok

/-- The bytecode computes `floorImpl` within 16 CUs. -/
theorem floor_impl_local : Satisfies Generated.Code.floor.prog 0 floorImplSpec := by
  vcgen_tac [floorImplSpec, floorSpec, floorImpl]

/-- The bytecode computes `floorImpl` within 16 CUs, wherever a program holds it. -/
theorem floor_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floor) :
    Satisfies p e floorImplSpec :=
  floor_impl_local.at_leaf floor_leaf h (by pc_free)

/-- The transcription is the spec's result on every bit pattern. -/
theorem floorImpl_eq (x : BitVec 64) : floorImpl x = keepNaN floor x := by
  unfold floorImpl floor
  have hX := x.isLt
  by_cases hg : 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64
  · obtain ⟨h1, h2⟩ := (j_lt_iff x).1 hg
    rw [ite_eq_left hg, j_toNat x h1 h2]
    have ht := and_mask (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) (by omega) x
    rw [show 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1 = 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega] at ht
    generalize hk : 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 = k at ht
    have hle := Nat.div_mul_le_self x.toNat (2 ^ k)
    have hkd := Nat.div_add_mod' x.toNat (2 ^ k)
    by_cases hs : (0xffffffffffffffff#64).slt x
    · -- `x ≥ +0`: truncate
      rw [slt_neg_one] at hs
      have hs' : sign x = false := by unfold sign; simp at hs ⊢; omega
      rw [ite_eq_left (by rw [slt_neg_one]; exact hs),
        keepNaN_general .down x h1 h2 0 (by omega) (by simp [roundUp, hs'])]
      apply BitVec.eq_of_toNat_eq
      rw [ht, BitVec.toNat_ofNat, hk, Nat.zero_mul, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · have hs' : sign x = true := by
        rw [slt_neg_one] at hs; unfold sign; simp at hs ⊢; omega
      rw [ite_eq_right hs]
      by_cases hr : x.toNat % 2 ^ k = 0
      · -- an integer already
        have hteq : (0xfffffffffffffffe#64 <<< (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) &&& x = x := by
          apply BitVec.eq_of_toNat_eq; rw [ht]; omega
        rw [ite_eq_left hteq, keepNaN_general .down x h1 h2 0 (by omega)
          (by simp [roundUp, hs', hk, hr])]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hk, Nat.zero_mul, Nat.add_zero]
        omega
      · -- a fraction: one unit more in magnitude
        have hteq : ¬ (0xfffffffffffffffe#64 <<< (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) &&& x = x := by
          intro h; have := congrArg BitVec.toNat h; rw [ht] at this; omega
        rw [ite_eq_right hteq, keepNaN_general .down x h1 h2 1 (by omega)
          (by simp [roundUp, hs', hk, hr])]
        apply BitVec.eq_of_toNat_eq
        rw [sub_mask _ _ (by omega), ht, BitVec.toNat_ofNat, hk,
          show 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1 = k by omega, Nat.one_mul]
  · rw [ite_eq_right hg]
    by_cases hb : 0x432#64 < (x >>> 52) &&& 0x7ff#64
    · rw [ite_eq_left hb, keepNaN_big _ x ((e_gt_iff x).1 hb)]
    · have h1 := mt (j_lt_iff x).2 hg
      have h2 := mt (e_gt_iff x).2 hb
      rw [ite_eq_right hb, keepNaN_small _ x (by omega)]
      have hsplit := toNat_split x
      by_cases hc : 0x8000000000000000#64 < x
      · -- negative and nonzero: `-1`
        rw [BitVec.lt_def] at hc
        have hs' : sign x = true := by unfold sign; simp at hc ⊢; omega
        have hup : roundUp .down (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = true := by
          simp only [roundUp, hs', Bool.true_and, bne_iff_ne, ne_eq]
          simp at hc
          split <;> omega
        rw [ite_eq_left (BitVec.lt_def.2 hc)]
        simp only [hs'] at hup ⊢
        simp only [hup, ite_true, roundExact_one]
      · rw [ite_eq_right hc]
        rw [BitVec.lt_def] at hc
        have hup : roundUp .down (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = false := by
          simp only [roundUp, sign]
          simp at hc
          split <;> simp <;> omega
        simp only [hup, and_sign]
        rfl

/-- `floorSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem floorSpec_feasible (p : Program) (e : Nat) : floorSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `floor`, the same for every build: `floorSpec` without its bound
(`Builtins/Correct.lean`). -/
def floorSem : SemSpec := floorSpec.sem

/-- `floor` meets `floorSpec`: `floor_impl_at` and `floorImpl_eq`. -/
theorem floor_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floor) :
    Verified p e (floorSem.withBound floorSpec.cuBound) :=
  show Verified p e floorSpec from {
  sat := (floor_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [floorImplSpec, floorSpec] at h ⊢; rw [h, floorImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floorSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `floor` must meet `floorSem`: this one does (within the harness bound). -/
theorem floor_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floor) :
    Correct p e floorSem :=
  (floor_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `|x| < 1` and not negative (`+0 ≤ x < 1`): the "`±0`" side of the small path: exactly 16 CUs, the longest path
(the conditions are the bytecode's branch tests). -/
def floorCuSpec : Spec :=
  { floorSpec with
    pre := fun s => 16 ≤ s.cu ∧ ¬ 0x432#64 - ((s.regs 1 >>> 52) &&& 0x7ff#64) < 0x34#64 ∧ ¬ 0x432#64 < ((s.regs 1 >>> 52) &&& 0x7ff#64) ∧
      ¬ 0x8000000000000000#64 < s.regs 1
    post := fun s s' => s'.cu + 16 = s.cu }

theorem floor_cu_worst_local : Satisfies Generated.Code.floor.prog 0 floorCuSpec := by
  vcgen_tac [floorCuSpec, floorSpec]

theorem floor_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floor) :
    Satisfies p e floorCuSpec :=
  floor_cu_worst_local.at_leaf floor_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `0.25` (`0x3fd0000000000000`), 16 CUs. -/
def floorWitnessAt (e : Nat) : State := argState e 16 0x3fd0000000000000#64 0 0 0

/-- The result plus one. -/
def floorPostPlusOne (s s' : State) : Prop := s'.regs 0 = keepNaN floor (s.regs 1) + 1

theorem floor_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floor) :
    ¬ Correct p e { floorSem with post := floorPostPlusOne } :=
  have hp : floorSpec.pre (floorWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floorSpec) (floor_verified_at p e h).sat
    (floor_verified_at p e h).cuIndep (floorWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [floorSpec, floorPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem floor_not_cu15_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floor) :
    ¬ Satisfies p e { floorSpec with cuBound := fun _ => 15 } :=
  (floor_cu_worst_at p e h).refute_cu (floorWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
