import Sbpf.VcgenTac
import Builtins.Generated.Code.Trunc
import Builtins.Contains
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Trunc.Spec
import Builtins.Correct
import Builtins.Float.RoundIntMath

/-!
# `trunc`: f64 round toward zero (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the operand's
IEEE-754 bit pattern in `r1`, the result's in `r0`; the wrapper reaches it through
`callx` (the call site `Generated/Entries.lean` records). `trunc` is the libm symbol
codegen calls for `f64::trunc`, `f64::fract`, `f64::div_euclid` (`docs/libcalls.md`); source `src/float/trunc.rs`.

The bytecode (`Builtins.Generated.Code.trunc`, slot `e + k` of a program that holds it from
slot `e`; an `lddw` takes two slots), with `E = (x >> 52) & 0x7ff` the biased exponent and `j = 0x432 - E`
(`1074 - E`, wrapping, so `j < 52` is `1023 ≤ E ≤ 1074`):

```
e+0   r0 = r1
e+1   r1 >>= 0x34
e+2   r1 &= 0x7ff
e+3   r2 = 0x432
e+4   r2 -= r1
e+5   r3 = 0x34
e+6   if r3 > r2 goto +0x5
e+7   if r1 > 0x432 goto +0x8
e+8   r1 = -0x8000000000000000 ll
e+10  r0 &= r1
e+11  goto +0x4
e+12  r1 = -0x2
e+13  r1 <<= r2
e+14  r1 &= r0
e+15  r0 = r1
e+16  exit
```

* `j < 52` (`1 ≤ |x| < 2^52`): `x &&& (-2 << j)`, the `j + 1` fraction bits cleared;
* `E > 1074` (`|x| ≥ 2^52`, `±∞`, NaN): `x`;
* else (`|x| < 1`): `x &&& 2^63`, `±0`.

Contract (`truncSpec`, `Trunc/Spec.lean`): `r0 = keepNaN trunc r1`, the model's
`roundToIntegral` in this direction (`Ieee754/Binary64/RoundToInt.lean`), and a NaN
operand comes back unchanged, bit for bit (a signaling NaN is not quieted). Signed zeros
are exact: a result that is zero has the sign of the operand. The function is a leaf
with no load or store: empty footprint, no call-depth headroom needed.

Proof, in two layers:

1. `trunc_impl`: the bytecode computes `truncImpl`, a `BitVec 64` transcription whose
   `if`s are its branches (`vcgen_tac`).
2. `truncImpl_eq`: `truncImpl x = keepNaN trunc x` for every bit pattern, by the
   range lemmas of `Builtins/Float/RoundIntMath.lean` (`keepNaN_general`,
   `keepNaN_small`, `keepNaN_big`) and the bit-level ones (`and_mask`, `sub_mask`, …).

`Satisfies.mono` combines them into `trunc_verified`.

CU bound 12: every path but the "return the operand" one (9 CUs) takes exactly 12: `1 ≤ |x| < 2^52`
(clear the fraction) and `|x| < 1` (`±0`). No vacuity (`Sbpf/NoVacuity.lean`): `trunc_not_wrong_post`
refutes the post with the result plus one for every build; `trunc_cu_worst` shows that
every operand with `1 ≤ |x| < 2^52` takes exactly 12 CUs, so `trunc_not_cu11` refutes the bound
11 with the operand `1.5` (`program-test`'s `worst_cu` scenario).

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.trunc`): the layer-1 proof runs on the code alone
(`Generated.Code.trunc.prog`, from slot 0) and moves to `p` by `Satisfies.at_leaf`.
`Builtins/Float/Trunc.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `trunc` is a leaf: it stays in its slots and calls nothing. -/
theorem trunc_leaf : Generated.Code.trunc.LeafOk := by leaf_ok

/-- The bytecode of `trunc`, transcribed: each `if` is one of its branches, in order. -/
def truncImpl (x : BitVec 64) : BitVec 64 :=
  if 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64 then
    (0xfffffffffffffffe#64 <<< ((0x432#64 - ((x >>> 52) &&& 0x7ff#64)).toNat % 64)) &&& x
  else if 0x432#64 < (x >>> 52) &&& 0x7ff#64 then x
  else x &&& 0x8000000000000000#64

/-- `truncSpec` with the post `r0 = truncImpl r1`: the bytecode is the transcription. -/
def truncImplSpec : Spec :=
  { truncSpec with post := fun s s' => s'.regs 0 = truncImpl (s.regs 1) }

/-- The bytecode computes `truncImpl` within 12 CUs. -/
theorem trunc_impl_local : Satisfies Generated.Code.trunc.prog 0 truncImplSpec := by
  vcgen_tac [truncImplSpec, truncSpec, truncImpl]

theorem trunc_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.trunc) :
    Satisfies p e truncImplSpec :=
  trunc_impl_local.at_leaf trunc_leaf h (by pc_free)

/-- The transcription is the spec's result on every bit pattern. -/
theorem truncImpl_eq (x : BitVec 64) : truncImpl x = keepNaN trunc x := by
  unfold truncImpl trunc
  by_cases hg : 0x432#64 - ((x >>> 52) &&& 0x7ff#64) < 0x34#64
  · obtain ⟨h1, h2⟩ := (j_lt_iff x).1 hg
    rw [ite_eq_left hg, keepNaN_general .towardZero x h1 h2 0 (by omega) (by simp [roundUp])]
    apply BitVec.eq_of_toNat_eq
    rw [j_toNat x h1 h2, and_mask _ (by omega), BitVec.toNat_ofNat,
      show 1074 - x.toNat / 2 ^ 52 % 2 ^ 11 + 1 = 1075 - x.toNat / 2 ^ 52 % 2 ^ 11 by omega]
    have := Nat.div_mul_le_self x.toNat (2 ^ (1075 - x.toNat / 2 ^ 52 % 2 ^ 11))
    have := x.isLt
    rw [Nat.zero_mul, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [ite_eq_right hg]
    by_cases hb : 0x432#64 < (x >>> 52) &&& 0x7ff#64
    · rw [ite_eq_left hb, keepNaN_big _ x ((e_gt_iff x).1 hb)]
    · have h1 := mt (j_lt_iff x).2 hg
      have h2 := mt (e_gt_iff x).2 hb
      rw [ite_eq_right hb, keepNaN_small _ x (by omega)]
      simp [roundUp, and_sign]

/-- `truncSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem truncSpec_feasible (p : Program) (e : Nat) : truncSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The semantics of `trunc`, the same for every build: `truncSpec` without its bound
(`Builtins/Correct.lean`). -/
def truncSem : SemSpec := truncSpec.sem

/-- `trunc` meets `truncSpec`: `trunc_impl` and `truncImpl_eq`. -/
theorem trunc_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.trunc) :
    Verified p e (truncSem.withBound truncSpec.cuBound) :=
  show Verified p e truncSpec from {
  sat := (trunc_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [truncImplSpec, truncSpec] at h ⊢; rw [h, truncImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := truncSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `trunc` must meet `truncSem`: this one does (within the harness bound). -/
theorem trunc_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.trunc) :
    Correct p e truncSem :=
  (trunc_verified_at p e h).correct

/-! ## No vacuity -/

/-- The operands with `1 ≤ |x| < 2^52` (`j < 52`): the clearing path: exactly 12 CUs, the longest path
(the conditions are the bytecode's branch tests). -/
def truncCuSpec : Spec :=
  { truncSpec with
    pre := fun s => 12 ≤ s.cu ∧ 0x432#64 - ((s.regs 1 >>> 52) &&& 0x7ff#64) < 0x34#64
    post := fun s s' => s'.cu + 12 = s.cu }

theorem trunc_cu_worst_local : Satisfies Generated.Code.trunc.prog 0 truncCuSpec := by
  vcgen_tac [truncCuSpec, truncSpec]

theorem trunc_cu_worst_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.trunc) :
    Satisfies p e truncCuSpec :=
  trunc_cu_worst_local.at_leaf trunc_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `1.5` (`0x3ff8000000000000`), 12 CUs. -/
def truncWitnessAt (e : Nat) : State := argState e 12 0x3ff8000000000000#64 0 0 0

/-- The result plus one. -/
def truncPostPlusOne (s s' : State) : Prop := s'.regs 0 = keepNaN trunc (s.regs 1) + 1

theorem trunc_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.trunc) :
    ¬ Correct p e { truncSem with post := truncPostPlusOne } :=
  have hp : truncSpec.pre (truncWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := truncSpec) (trunc_verified_at p e h).sat (trunc_verified_at p e h).cuIndep (truncWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [truncSpec, truncPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem trunc_not_cu11_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.trunc) :
    ¬ Satisfies p e { truncSpec with cuBound := fun _ => 11 } :=
  (trunc_cu_worst_at p e h).refute_cu (truncWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
