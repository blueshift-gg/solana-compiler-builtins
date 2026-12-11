import Sbpf.VcgenTac
import Builtins.Generated.Code.Round
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.RoundAway.Spec
import Builtins.Correct
import Builtins.Float.RoundIntMath

/-!
# `round`: f64 round to nearest, ties away from zero (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the operand's
IEEE-754 bit pattern in `r1`, the result's in `r0`; the wrapper reaches it through
`callx` (the call site `Generated/Entries.lean` records). `round` is the libm symbol
codegen calls for `f64::round` (`docs/libcalls.md`); source `src/float/round.rs`.

The bytecode (`Builtins.Generated.Code.round`, slot `e + k` of a program that holds it from
slot `e`; an `lddw` takes two slots), with `E = (x >> 52) & 0x7ff` the biased exponent and `j = 0x432 - E`
(`1074 - E`, wrapping, so `j < 52` is `1023 ≤ E ≤ 1074`):

```
e+0   r0 = r1
e+1   r1 >>= 0x34
e+2   r1 &= 0x7ff
e+3   r2 = 0x432
e+4   r2 -= r1
e+5   r3 = 0x34
e+6   if r3 > r2 goto +0xc
e+7   if r1 > 0x432 goto +0x12
e+8   r2 = -0x8000000000000000 ll
e+10  r0 &= r2
e+11  r3 = 0x3ff0000000000000 ll
e+13  r2 = r0
e+14  r2 |= r3
e+15  if r1 == 0x3fe goto +0x1
e+16  r2 = r0
e+17  r0 = r2
e+18  goto +0x7
e+19  r1 = -0x2
e+20  r1 <<= r2
e+21  r3 = 0x1
e+22  r3 <<= r2
e+23  r3 += r0
e+24  r3 &= r1
e+25  r0 = r3
e+26  exit
```

* `j < 52` (`1 ≤ |x| < 2^52`): `((1 << j) + x) &&& (-2 << j)`: half a unit added, then the
  fraction cleared (a carry into the exponent field is the next power of two);
* `E > 1074` (`|x| ≥ 2^52`, `±∞`, NaN): `x`;
* `E = 1022` (`0.5 ≤ |x| < 1`): `(x &&& 2^63) ||| 1.0`, `±1`;
* else (`|x| < 0.5`): `x &&& 2^63`, `±0`.

The files are named `RoundAway` because `Builtins/Float/Round.lean` holds the shared
rounding lemmas of the model.

Contract (`roundSpec`, `RoundAway/Spec.lean`): `r0 = keepNaN round r1`, the model's
`roundToIntegral` in this direction (`Ieee754/Binary64/RoundToInt.lean`), and a NaN
operand comes back unchanged, bit for bit (a signaling NaN is not quieted). Signed zeros
are exact: a result that is zero has the sign of the operand. The function is a leaf
with no load or store: empty footprint, no call-depth headroom needed.

Proof, in two layers:

1. `round_impl`: the bytecode computes `roundImpl`, a `BitVec 64` transcription whose
   `if`s are its branches (`vcgen_tac`).
2. `roundImpl_eq`: `roundImpl x = keepNaN round x` for every bit pattern, by the
   range lemmas of `Builtins/Float/RoundIntMath.lean` (`keepNaN_general`,
   `keepNaN_small`, `keepNaN_big`) and the bit-level ones (`and_mask`, `sub_mask`, …).

`Satisfies.mono` combines them into `round_verified`.

CU bound 18: the longest path is `|x| < 0.5` (`E ≤ 1021`), 18 CUs; the clearing path costs 15. No vacuity (`Sbpf/NoVacuity.lean`): `round_not_wrong_post`
refutes the post with the result plus one for every build; `round_cu_worst` shows that
every operand with `|x| < 0.5` takes exactly 18 CUs, so `round_not_cu17` refutes the bound
17 with the operand `0.25` (`program-test`'s `worst_cu` scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.round`): the layer-1 proof runs on the code alone
(`Generated.Code.round.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/RoundAway.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `round` is a leaf: it stays in its slots and calls nothing. -/
theorem round_leaf : Generated.Code.round.LeafOk := by leaf_ok

/-- The bytecode of `round`, transcribed: each `if` is one of its branches, in order. -/
def roundImpl (x : BitVec 64) : BitVec 64 :=
  if 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64 then
    ((1#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) + x) &&&
      (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64))
  else if 0x432#64 < (x >>> 52) &&& 0x7ff#64 then x
  else if (x >>> 52) &&& 0x7ff#64 = 0x3fe#64 then
    (x &&& 0x8000000000000000#64) ||| 0x3ff0000000000000#64
  else x &&& 0x8000000000000000#64

/-- `roundSpec` with the post `r0 = roundImpl r1`: the bytecode is the transcription. -/
def roundImplSpec : Spec :=
  { roundSpec with post := fun s s' => s'.regs 0 = roundImpl (s.regs 1) }

/-- The bytecode computes `roundImpl` within 18 CUs. -/
theorem round_impl_local : Satisfies Generated.Code.round.prog 0 roundImplSpec := by
  vcgen_tac [roundImplSpec, roundSpec, roundImpl]

theorem round_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.round) :
    Satisfies p e roundImplSpec :=
  round_impl_local.at_leaf round_leaf h (by pc_free)

/-- The transcription is the spec's result on every bit pattern. -/
theorem roundImpl_eq (x : BitVec 64) : roundImpl x = keepNaN round x := by
  unfold roundImpl round
  have hX := x.isLt
  have hsplit := toNat_split x
  by_cases hg : 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64
  · obtain ⟨h1, h2⟩ := (j_lt_iff x).1 hg
    rw [ite_eq_left hg, j_toNat x h1 h2, BitVec.and_comm]
    have ht := and_mask (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) (by omega)
      ((1#64 <<< (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) + x)
    have hy : ((1#64 <<< (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) + x).toNat =
        x.toNat + 2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) := by
      rw [BitVec.toNat_add, one_shl_toNat _ (by omega)]
      have : 2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) ≤ 2 ^ 51 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.two_pow_pos (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)
      rw [Nat.add_comm]
      apply Nat.mod_eq_of_lt
      omega
    rw [hy, show 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1 = 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega,
      add_clear _ _ _ (Nat.pow_lt_pow_right (by decide) (by omega))] at ht
    have hj2 : 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) =
        2 * 2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [keepNaN_general .nearestAway x h1 h2
      (if 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) ≤
          x.toNat % 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) + 2 ^ (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)
        then 1 else 0) (by split <;> omega) ?hup]
    · apply BitVec.eq_of_toNat_eq
      rw [ht, BitVec.toNat_ofNat]
      have := Nat.div_mul_le_self x.toNat (2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11))
      have : 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) ≤ 2 ^ 52 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact (Nat.mod_eq_of_lt (by split <;> omega)).symm
    · generalize x.toNat % 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) = r
      rw [hj2]
      simp only [roundUp, decide_eq_true_eq]
      split <;> split <;> omega
  · rw [ite_eq_right hg]
    by_cases hb : 0x432#64 < (x >>> 52) &&& 0x7ff#64
    · rw [ite_eq_left hb, keepNaN_big _ x ((e_gt_iff x).1 hb)]
    · have h1 := mt (j_lt_iff x).2 hg
      have h2 := mt (e_gt_iff x).2 hb
      rw [ite_eq_right hb, keepNaN_small _ x (by omega)]
      have hf := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide)
      by_cases hc : (x >>> 52) &&& 0x7ff#64 = 0x3fe#64
      · -- `0.5 ≤ |x| < 1`: `±1`
        rw [ite_eq_left hc, sign_or_one]
        have hE : x.toNat / 2 ^ 52 % 2 ^ 11 = 1022 := by
          have := congrArg BitVec.toNat hc; rw [e_toNat] at this; simpa using this
        have hup : roundUp .nearestAway (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = true := by
          simp only [roundUp, hE]
          simp
          omega
        simp only [hup, ite_true]
      · -- `|x| < 0.5`: `±0`
        rw [ite_eq_right hc, and_sign]
        have hE : x.toNat / 2 ^ 52 % 2 ^ 11 ≠ 1022 := by
          intro h; apply hc; apply BitVec.eq_of_toNat_eq; rw [e_toNat, h]; rfl
        have hup : roundUp .nearestAway (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = false := by
          simp only [roundUp, decide_eq_false_iff_not, Nat.not_le]
          split
          · have : 2 ^ 53 ≤ 2 ^ 1074 := by apply Nat.pow_le_pow_right <;> decide
            omega
          · have : 2 ^ 54 ≤ 2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            omega
        simp only [hup]
        rfl

/-- `roundSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem roundSpec_feasible (p : Program) (e : Nat) : roundSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `round`, the same for every build: `roundSpec` without its bound
(`Builtins/Correct.lean`). -/
def roundSem : SemSpec := roundSpec.sem

/-- `round` meets `roundSpec`: `round_impl` and `roundImpl_eq`. -/
theorem round_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.round) :
    Verified p e (roundSem.withBound roundSpec.cuBound) :=
  show Verified p e roundSpec from {
  sat := (round_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [roundImplSpec, roundSpec] at h ⊢; rw [h, roundImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := roundSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `round` must meet `roundSem`: this one does (within the harness bound). -/
theorem round_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.round) :
    Correct p e roundSem :=
  (round_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `|x| < 0.5` (`E ≤ 1021`): exactly 18 CUs, the longest path
(the conditions are the bytecode's branch tests). -/
def roundCuSpec : Spec :=
  { roundSpec with
    pre := fun s => 18 ≤ s.cu ∧ ¬ 0x432#64 - ((s.regs 1 >>> 52) &&& 0x7ff#64) < 0x34#64 ∧ ¬ 0x432#64 < ((s.regs 1 >>> 52) &&& 0x7ff#64) ∧
      ¬ ((s.regs 1 >>> 52) &&& 0x7ff#64) = 0x3fe#64
    post := fun s s' => s'.cu + 18 = s.cu }

theorem round_cu_worst_local : Satisfies Generated.Code.round.prog 0 roundCuSpec := by
  vcgen_tac [roundCuSpec, roundSpec]

theorem round_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.round) :
    Satisfies p e roundCuSpec :=
  round_cu_worst_local.at_leaf round_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `0.25` (`0x3fd0000000000000`), 18 CUs. -/
def roundWitnessAt (e : Nat) : State := argState e 18 0x3fd0000000000000#64 0 0 0

/-- The result plus one. -/
def roundPostPlusOne (s s' : State) : Prop := s'.regs 0 = keepNaN round (s.regs 1) + 1

theorem round_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.round) :
    ¬ Correct p e { roundSem with post := roundPostPlusOne } :=
  have hp : roundSpec.pre (roundWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := roundSpec) (round_verified_at p e h).sat (round_verified_at p e h).cuIndep (roundWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [roundSpec, roundPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem round_not_cu17_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.round) :
    ¬ Satisfies p e { roundSpec with cuBound := fun _ => 17 } :=
  (round_cu_worst_at p e h).refute_cu (roundWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
