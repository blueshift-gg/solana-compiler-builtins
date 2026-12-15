import Sbpf.VcgenTac
import Builtins.Generated.Code.Rint
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Rint.Spec
import Builtins.Correct
import Builtins.Float.RoundIntMath

/-!
# `rint`: f64 round to nearest, ties to even (Rust's `round_ties_even`) (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the operand's
IEEE-754 bit pattern in `r1`, the result's in `r0`; the wrapper reaches it through
`callx` (the call site `Generated/Entries.lean` records). `rint` is the libm symbol
codegen calls for `f64::round_ties_even` (`docs/libcalls.md`); source `src/float/rint.rs`.

The bytecode (`Builtins.Generated.Code.rint`, slot `e + k` of a program that holds it from
slot `e`; an `lddw` takes two slots), with `E = (x >> 52) & 0x7ff` the biased exponent and `j = 0x432 - E`
(`1074 - E`, wrapping, so `j < 52` is `1023 ≤ E ≤ 1074`):

```
e+0   r0 = r1
e+1   r2 = r0
e+2   r2 >>= 0x34
e+3   r2 &= 0x7ff
e+4   r1 = 0x432
e+5   r1 -= r2
e+6   r3 = 0x34
e+7   if r3 > r1 goto +0xf
e+8   if r2 > 0x432 goto +0x1a
e+9   r2 = -0x8000000000000000 ll
e+11  r1 = r0
e+12  r1 &= r2
e+13  r3 = 0x3ff0000000000000 ll
e+15  r2 = r1
e+16  r2 |= r3
e+17  r0 <<= 0x1
e+18  r3 = 0x7fc0000000000000 ll
e+20  if r0 > r3 goto +0xd
e+21  r2 = r1
e+22  goto +0xb
e+23  r2 = -0x1
e+24  r2 <<= r1
e+25  r2 ^= -0x1
e+26  r2 += r0
e+27  r0 >>= r1
e+28  r0 >>= 0x1
e+29  r0 &= 0x1
e+30  r2 += r0
e+31  r3 = -0x2
e+32  r3 <<= r1
e+33  r2 &= r3
e+34  r0 = r2
e+35  exit
```

* `j < 52` (`1 ≤ |x| < 2^52`): `(x + (2^j - 1) + odd) &&& (-2 << j)` with
  `2^j - 1 = !(-1 << j)` and `odd = x >> j >> 1 & 1`, the units bit (for `j = 51` the low
  bit of the exponent field, which is 1 for `E = 1023`, as the units digit `1` is): a
  tie carries only from an odd units digit;
* `E > 1074` (`|x| ≥ 2^52`, `±∞`, NaN): `x`;
* `x << 1 > 0x7fc0…` (`0.5 < |x| < 1`): `(x &&& 2^63) ||| 1.0`, `±1`;
* else (`|x| ≤ 0.5`): `x &&& 2^63`, `±0`.

Contract (`rintSpec`, `Rint/Spec.lean`): `r0 = keepNaN roundEven r1`, the model's
`roundToIntegral` in this direction (`Ieee754/Binary64/RoundToInt.lean`), and a NaN
operand comes back unchanged, bit for bit (a signaling NaN is not quieted). Signed zeros
are exact: a result that is zero has the sign of the operand. The function is a leaf
with no load or store: empty footprint, no call-depth headroom needed.

Proof, in two layers:

1. `rint_impl`: the bytecode computes `rintImpl`, a `BitVec 64` transcription whose
   `if`s are its branches (`vcgen_tac`).
2. `rintImpl_eq`: `rintImpl x = keepNaN roundEven x` for every bit pattern, by the
   range lemmas of `Builtins/Float/RoundIntMath.lean` (`keepNaN_general`,
   `keepNaN_small`, `keepNaN_big`) and the bit-level ones (`and_mask`, `sub_mask`, …).

`Satisfies.mono` combines them into `rint_verified`.

CU bound 22: the longest path is `|x| ≤ 0.5`, 22 CUs; the clearing path costs 21. No vacuity (`Sbpf/NoVacuity.lean`): `rint_not_wrong_post`
refutes the post with the result plus one for every build; `rint_cu_worst` shows that
every operand with `|x| ≤ 0.5` takes exactly 22 CUs, so `rint_not_cu21` refutes the bound
21 with the operand `0.25` (`program-test`'s `worst_cu` scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.rint`): the layer-1 proof runs on the code alone
(`Generated.Code.rint.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Rint.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `rint` is a leaf: it stays in its slots and calls nothing. -/
theorem rint_leaf : Generated.Code.rint.LeafOk := by leaf_ok

/-- The bytecode of `rint`, transcribed: each `if` is one of its branches, in order. -/
def rintImpl (x : BitVec 64) : BitVec 64 :=
  if 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64 then
    ((((0xffffffffffffffff#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) ^^^
        0xffffffffffffffff#64) + x) +
      (((x >>> ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) >>> 1) &&& 1#64)) &&&
      (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64))
  else if 0x432#64 < (x >>> 52) &&& 0x7ff#64 then x
  else if 0x7fc0000000000000#64 < x <<< 1 then
    (x &&& 0x8000000000000000#64) ||| 0x3ff0000000000000#64
  else x &&& 0x8000000000000000#64

/-- `rintSpec` with the post `r0 = rintImpl r1`: the bytecode is the transcription. -/
def rintImplSpec : Spec :=
  { rintSpec with post := fun s s' => s'.regs 0 = rintImpl (s.regs 1) }

/-- The bytecode computes `rintImpl` within 22 CUs. -/
theorem rint_impl_local : Satisfies Generated.Code.rint.prog 0 rintImplSpec := by
  vcgen_tac [rintImplSpec, rintSpec, rintImpl]

theorem rint_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rint) :
    Satisfies p e rintImplSpec :=
  rint_impl_local.at_leaf rint_leaf h (by pc_free)

/-- The transcription is the spec's result on every bit pattern. -/
theorem rintImpl_eq (x : BitVec 64) : rintImpl x = keepNaN roundEven x := by
  unfold rintImpl roundEven
  have hX := x.isLt
  have hsplit := toNat_split x
  by_cases hg : 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64
  · obtain ⟨h1, h2⟩ := (j_lt_iff x).1 hg
    rw [ite_eq_left hg, j_toNat x h1 h2, BitVec.and_comm]
    have hodd := odd_toNat x (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)
    rw [show 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1 = 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega] at hodd
    have hq := q_mod_two x h1 h2
    generalize hy : (((0xffffffffffffffff#64 <<< (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) ^^^
        0xffffffffffffffff#64) + x) + (((x >>> (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) >>> 1) &&& 1#64) = y
    have ht := and_mask (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) (by omega) y
    have hj := Nat.two_pow_pos (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)
    have hj51 : 2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) ≤ 2 ^ 51 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hj2 : 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) =
        2 * 2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hodd1 : x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hyv : y.toNat = x.toNat + (2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) - 1 +
        x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) % 2) := by
      rw [← hy, BitVec.toNat_add, BitVec.toNat_add, low_ones_toNat _ (by omega), hodd]
      generalize x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) % 2 = o at *
      generalize 2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) = P at *
      rw [Nat.mod_eq_of_lt (a := P - 1 + x.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hyv, show 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1 = 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega,
      add_clear _ _ _ (by omega)] at ht
    rw [keepNaN_general .nearestEven x h1 h2
      (if 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) ≤ x.toNat % 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) +
          (2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) - 1 +
            x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) % 2)
        then 1 else 0) (by split <;> omega) ?hup]
    · apply BitVec.eq_of_toNat_eq
      rw [ht, BitVec.toNat_ofNat]
      have := Nat.div_mul_le_self x.toNat (2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11))
      have : 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) ≤ 2 ^ 52 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.mod_eq_of_lt (by split <;> omega)).symm
    · simp only [roundUp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      rw [hq]
      generalize x.toNat % 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) = r
      generalize x.toNat / 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) % 2 = o at *
      rw [hj2]
      split <;> split <;> omega
  · rw [ite_eq_right hg]
    by_cases hb : 0x432#64 < (x >>> 52) &&& 0x7ff#64
    · rw [ite_eq_left hb, keepNaN_big _ x ((e_gt_iff x).1 hb)]
    · have h1 := mt (j_lt_iff x).2 hg
      have h2 := mt (e_gt_iff x).2 hb
      rw [ite_eq_right hb, keepNaN_small _ x (by omega)]
      have hf := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide)
      have hsh : (x <<< 1).toNat = (x.toNat / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 + x.toNat % 2 ^ 52) * 2 := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega
      by_cases hc : 0x7fc0000000000000#64 < x <<< 1
      · -- `0.5 < |x| < 1`: `±1`
        rw [ite_eq_left hc, sign_or_one]
        rw [BitVec.lt_def, hsh] at hc
        have hup : roundUp .nearestEven (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = true := by
          simp only [BitVec.toNat_ofNat] at hc
          have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = 1022 := by omega
          simp only [roundUp, hE, Bool.or_eq_true, decide_eq_true_eq]
          left
          simp only [Nat.reduceEqDiff, ite_false]
          omega
        simp only [hup, ite_true]
      · -- `|x| ≤ 0.5`: `±0`
        rw [ite_eq_right hc, and_sign]
        rw [BitVec.lt_def, hsh] at hc
        have hup : roundUp .nearestEven (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = false := by
          simp only [BitVec.toNat_ofNat] at hc
          simp only [roundUp, Nat.zero_mod, show ((0 : Nat) == 1) = false from rfl, Bool.and_false,
            Bool.or_false, decide_eq_false_iff_not, Nat.not_lt]
          split
          · have : 2 ^ 53 ≤ 2 ^ 1074 := by apply Nat.pow_le_pow_right <;> decide
            omega
          · by_cases hE : x.toNat / 2 ^ 52 % 2 ^ 11 = 1022
            · rw [hE]; omega
            · have : 2 ^ 54 ≤ 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) :=
                Nat.pow_le_pow_right (by decide) (by omega)
              omega
        simp only [hup]
        rfl

/-- `rintSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem rintSpec_feasible (p : Program) (e : Nat) : rintSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `rint`, the same for every build: `rintSpec` without its bound
(`Builtins/Correct.lean`). -/
def rintSem : SemSpec := rintSpec.sem

/-- `rint` meets `rintSpec`: `rint_impl` and `rintImpl_eq`. -/
theorem rint_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rint) :
    Verified p e (rintSem.withBound rintSpec.cuBound) :=
  show Verified p e rintSpec from {
  sat := (rint_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [rintImplSpec, rintSpec] at h ⊢; rw [h, rintImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := rintSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `rint` must meet `rintSem`: this one does (within the harness bound). -/
theorem rint_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rint) :
    Correct p e rintSem :=
  (rint_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `|x| ≤ 0.5`: exactly 22 CUs, the longest path
(the conditions are the bytecode's branch tests). -/
def rintCuSpec : Spec :=
  { rintSpec with
    pre := fun s => 22 ≤ s.cu ∧ ¬ 0x432#64 - ((s.regs 1 >>> 52) &&& 0x7ff#64) < 0x34#64 ∧ ¬ 0x432#64 < ((s.regs 1 >>> 52) &&& 0x7ff#64) ∧
      ¬ 0x7fc0000000000000#64 < s.regs 1 <<< 1
    post := fun s s' => s'.cu + 22 = s.cu }

theorem rint_cu_worst_local : Satisfies Generated.Code.rint.prog 0 rintCuSpec := by
  vcgen_tac [rintCuSpec, rintSpec]

theorem rint_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rint) :
    Satisfies p e rintCuSpec :=
  rint_cu_worst_local.at_leaf rint_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `0.25` (`0x3fd0000000000000`), 22 CUs. -/
def rintWitnessAt (e : Nat) : State := argState e 22 0x3fd0000000000000#64 0 0 0

/-- The result plus one. -/
def rintPostPlusOne (s s' : State) : Prop := s'.regs 0 = keepNaN roundEven (s.regs 1) + 1

theorem rint_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rint) :
    ¬ Correct p e { rintSem with post := rintPostPlusOne } :=
  have hp : rintSpec.pre (rintWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := rintSpec) (rint_verified_at p e h).sat (rint_verified_at p e h).cuIndep (rintWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [rintSpec, rintPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem rint_not_cu21_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.rint) :
    ¬ Satisfies p e { rintSpec with cuBound := fun _ => 21 } :=
  (rint_cu_worst_at p e h).refute_cu (rintWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
