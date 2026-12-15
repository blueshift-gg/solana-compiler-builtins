import Sbpf.VcgenTac
import Builtins.Generated.Code.Ceil
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Ceil.Spec
import Builtins.Correct
import Builtins.Float.RoundIntMath

/-!
# `ceil`: f64 round toward `+∞` (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the operand's
IEEE-754 bit pattern in `r1`, the result's in `r0`; the wrapper reaches it through
`callx` (the call site `Generated/Entries.lean` records). `ceil` is the libm symbol
codegen calls for `f64::ceil` (`docs/libcalls.md`); source `src/float/ceil.rs`.

The bytecode (`Builtins.Generated.Code.ceil`, slot `e + k` of a program that holds it from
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
e+8   if r2 > 0x432 goto +0x11
e+9   r0 = 0x3ff0000000000000 ll
e+11  if r1 s> 0x0 goto +0xe
e+12  r2 = -0x8000000000000000 ll
e+14  r1 &= r2
e+15  r0 = r1
e+16  goto +0x9
e+17  r2 = -0x2
e+18  r2 <<= r3
e+19  r0 = r2
e+20  r0 &= r1
e+21  r3 = 0x0
e+22  if r3 s> r1 goto +0x3
e+23  if r0 != r1 goto +0x1
e+24  goto +0x1
e+25  r0 -= r2
e+26  exit
```

* `j < 52` (`1 ≤ |x| < 2^52`): `t = (-2 << j) &&& x`, the fraction cleared; for a positive
  `x` with a nonzero fraction (`t ≠ x`) one unit more, `t - (-2 << j)` (`t + 2^(j+1)`);
* `E > 1074` (`|x| ≥ 2^52`, `±∞`, NaN): `x`;
* else (`|x| < 1`): `1` if `x > 0` as a signed word (positive and nonzero), else
  `x &&& 2^63` (`+0`, or `-0` for `x ≤ -0`).

Contract (`ceilSpec`, `Ceil/Spec.lean`): `r0 = keepNaN ceil r1`, the model's
`roundToIntegral` in this direction (`Ieee754/Binary64/RoundToInt.lean`), and a NaN
operand comes back unchanged, bit for bit (a signaling NaN is not quieted). Signed zeros
are exact: a result that is zero has the sign of the operand. The function is a leaf
with no load or store: empty footprint, no call-depth headroom needed.

Proof, in two layers:

1. `ceil_impl`: the bytecode computes `ceilImpl`, a `BitVec 64` transcription whose
   `if`s are its branches (`vcgen_tac`).
2. `ceilImpl_eq`: `ceilImpl x = keepNaN ceil x` for every bit pattern, by the
   range lemmas of `Builtins/Float/RoundIntMath.lean` (`keepNaN_general`,
   `keepNaN_small`, `keepNaN_big`) and the bit-level ones (`and_mask`, `sub_mask`, …).

`Satisfies.mono` combines them into `ceil_verified`.

CU bound 16: the longest paths, 16 CUs, are a positive `x` with a fraction in `[1, 2^52)` and
`-1 < x ≤ -0`. No vacuity (`Sbpf/NoVacuity.lean`): `ceil_not_wrong_post`
refutes the post with the result plus one for every build; `ceil_cu_worst` shows that
every operand with `-1 < x ≤ -0` takes exactly 16 CUs, so `ceil_not_cu15` refutes the bound
15 with the operand `-0.25` (`program-test`'s `worst_cu` scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.ceil`): the layer-1 proof runs on the code alone
(`Generated.Code.ceil.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Ceil.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `ceil` is a leaf: it stays in its slots and calls nothing. -/
theorem ceil_leaf : Generated.Code.ceil.LeafOk := by leaf_ok

/-- The bytecode of `ceil`, transcribed: each `if` is one of its branches, in order. -/
def ceilImpl (x : BitVec 64) : BitVec 64 :=
  if 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64 then
    if x.slt 0#64 then
      (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) &&& x
    else if (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) &&& x = x then x
    else ((0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) &&& x) -
      (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64))
  else if 0x432#64 < (x >>> 52) &&& 0x7ff#64 then x
  else if (0#64).slt x then 0x3ff0000000000000#64
  else x &&& 0x8000000000000000#64

/-- `ceilSpec` with the post `r0 = ceilImpl r1`: the bytecode is the transcription. -/
def ceilImplSpec : Spec :=
  { ceilSpec with post := fun s s' => s'.regs 0 = ceilImpl (s.regs 1) }

/-- The bytecode computes `ceilImpl` within 16 CUs. -/
theorem ceil_impl_local : Satisfies Generated.Code.ceil.prog 0 ceilImplSpec := by
  vcgen_tac [ceilImplSpec, ceilSpec, ceilImpl]

theorem ceil_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceil) :
    Satisfies p e ceilImplSpec :=
  ceil_impl_local.at_leaf ceil_leaf h (by pc_free)

/-- The transcription is the spec's result on every bit pattern. -/
theorem ceilImpl_eq (x : BitVec 64) : ceilImpl x = keepNaN ceil x := by
  unfold ceilImpl ceil
  have hX := x.isLt
  by_cases hg : 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64
  · obtain ⟨h1, h2⟩ := (j_lt_iff x).1 hg
    rw [ite_eq_left hg, j_toNat x h1 h2]
    have ht := and_mask (1074 - x.toNat / 2 ^ 52 % 2 ^ 11) (by omega) x
    rw [show 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1 = 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega] at ht
    generalize hk : 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 = k at ht
    have hle := Nat.div_mul_le_self x.toNat (2 ^ k)
    have hkd := Nat.div_add_mod' x.toNat (2 ^ k)
    by_cases hs : x.slt 0#64
    · -- `x ≤ -0`: truncate
      rw [slt_zero] at hs
      have hs' : sign x = true := by unfold sign; simp at hs ⊢; omega
      rw [ite_eq_left (by rw [slt_zero]; exact hs),
        keepNaN_general .up x h1 h2 0 (by omega) (by simp [roundUp, hs'])]
      apply BitVec.eq_of_toNat_eq
      rw [ht, BitVec.toNat_ofNat, hk, Nat.zero_mul, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · have hs' : sign x = false := by
        rw [slt_zero] at hs; unfold sign; simp at hs ⊢; omega
      rw [ite_eq_right hs]
      by_cases hr : x.toNat % 2 ^ k = 0
      · -- an integer already
        have hteq : (0xfffffffffffffffe#64 <<< (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) &&& x = x := by
          apply BitVec.eq_of_toNat_eq; rw [ht]; omega
        rw [ite_eq_left hteq, keepNaN_general .up x h1 h2 0 (by omega)
          (by simp [roundUp, hs', hk, hr])]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, hk, Nat.zero_mul, Nat.add_zero]
        omega
      · -- a fraction: one unit more in magnitude
        have hteq : ¬ (0xfffffffffffffffe#64 <<< (1074 - x.toNat / 2 ^ 52 % 2 ^ 11)) &&& x = x := by
          intro h; have := congrArg BitVec.toNat h; rw [ht] at this; omega
        rw [ite_eq_right hteq, keepNaN_general .up x h1 h2 1 (by omega)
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
      by_cases hc : (0#64).slt x
      · -- positive and nonzero: `1`
        rw [ite_eq_left hc]
        rw [zero_slt] at hc
        have hs' : sign x = false := by unfold sign; simp at hc ⊢; omega
        have hup : roundUp .up (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = true := by
          simp only [roundUp, hs', Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq]
          simp at hc
          split <;> omega
        simp only [hs'] at hup ⊢
        simp only [hup, ite_true, roundExact_one]
        rfl
      · rw [ite_eq_right hc]
        rw [zero_slt] at hc
        have hup : roundUp .up (sign x) 0
            (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then x.toNat % 2 ^ 52 else 2 ^ 52 + x.toNat % 2 ^ 52)
            (2 ^ (if x.toNat / 2 ^ 52 % 2 ^ 11 = 0 then 1074 else 1075 - x.toNat / 2 ^ 52 % 2 ^ 11)) = false := by
          simp only [roundUp, sign]
          simp at hc
          split <;> simp <;> omega
        simp only [hup, and_sign]
        rfl

/-- `ceilSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem ceilSpec_feasible (p : Program) (e : Nat) : ceilSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `ceil`, the same for every build: `ceilSpec` without its bound
(`Builtins/Correct.lean`). -/
def ceilSem : SemSpec := ceilSpec.sem

/-- `ceil` meets `ceilSpec`: `ceil_impl` and `ceilImpl_eq`. -/
theorem ceil_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceil) :
    Verified p e (ceilSem.withBound ceilSpec.cuBound) :=
  show Verified p e ceilSpec from {
  sat := (ceil_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [ceilImplSpec, ceilSpec] at h ⊢; rw [h, ceilImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := ceilSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `ceil` must meet `ceilSem`: this one does (within the harness bound). -/
theorem ceil_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceil) :
    Correct p e ceilSem :=
  (ceil_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `|x| < 1` and not positive (`-1 < x ≤ -0`): exactly 16 CUs, the longest path
(the conditions are the bytecode's branch tests). -/
def ceilCuSpec : Spec :=
  { ceilSpec with
    pre := fun s => 16 ≤ s.cu ∧ ¬ 0x432#64 - ((s.regs 1 >>> 52) &&& 0x7ff#64) < 0x34#64 ∧ ¬ 0x432#64 < ((s.regs 1 >>> 52) &&& 0x7ff#64) ∧
      ¬ (0#64).slt (s.regs 1)
    post := fun s s' => s'.cu + 16 = s.cu }

theorem ceil_cu_worst_local : Satisfies Generated.Code.ceil.prog 0 ceilCuSpec := by
  vcgen_tac [ceilCuSpec, ceilSpec]

theorem ceil_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceil) :
    Satisfies p e ceilCuSpec :=
  ceil_cu_worst_local.at_leaf ceil_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `-0.25` (`0xbfd0000000000000`), 16 CUs. -/
def ceilWitnessAt (e : Nat) : State := argState e 16 0xbfd0000000000000#64 0 0 0

/-- The result plus one. -/
def ceilPostPlusOne (s s' : State) : Prop := s'.regs 0 = keepNaN ceil (s.regs 1) + 1

theorem ceil_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceil) :
    ¬ Correct p e { ceilSem with post := ceilPostPlusOne } :=
  have hp : ceilSpec.pre (ceilWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := ceilSpec) (ceil_verified_at p e h).sat (ceil_verified_at p e h).cuIndep (ceilWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [ceilSpec, ceilPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem ceil_not_cu15_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.ceil) :
    ¬ Satisfies p e { ceilSpec with cuBound := fun _ => 15 } :=
  (ceil_cu_worst_at p e h).refute_cu (ceilWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
