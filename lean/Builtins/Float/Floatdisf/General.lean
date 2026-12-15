import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Entry
import Builtins.Float.FloatundisfMath
import Builtins.Witness
import Builtins.Generated.Code.Floatdisf
import Builtins.Contains
import Builtins.Float.Floatdisf.Spec
import Builtins.Correct

/-!
# `__floatdisf`: i64 to f32 (proved, for any program that holds its code)

ABI: the i64 in `r1`, the f32 result comes back zero-extended in `r0`.

The bytecode (`e` the slot from which a program holds `Builtins.Generated.Code.floatdisf`, `src/float/floatdisf.rs` with `u64_bits` inlined twice,
for `i ≥ 0` and for `|i|` under the sign bit; LLVM shares the last step of the lower
search and the tails between the two):

```
      if r1 s> -1 goto POS
      r1 = -r1                        ; |i|, at most 2^63
      if r1 > 0x7fffffff goto NHI
      (|i| < 2^31: the lower search on r1, r2 = 2^31 + (157 << 23), joins e + 9, 12, 15, 18)
e+19: r2 += -(1 << 23) ; r1 <<= 1
e+21: (the tail at bit 31) ; e+27: r1 += r2 ; r0 = r1 ; exit
POS:  if r1 > 0x7fffffff goto PHI
      (the lower search on r1, r2 = 157 << 23, joins e + 35, 38, 41, 44, the zero test,
       then e + 19 or e + 21)
NHI:  r0 = 2^31 + (190 << 23) ll ; r2 = 0
      if r2 s> r1 goto EXIT           ; |i| = 2^63 (`i64::MIN`): -2^63
      (the upper search on r1, r2 = 2^31 + (188 << 23), joins e + 60, 65, 70, 75)
e+78: r2 += -(1 << 23) ; r1 <<= 1
e+80: (the tail at bit 62) ; goto e + 27
PHI:  (the upper search, r2 = 188 << 23, joins e + 95, 100, 105, 110, then e + 78 or e + 80)
```

Contract: `r0` is the binary32 rounding (nearest, ties to even) of the i64 `r1`
(`Binary32.ofInt64`), zero-extended.

Proof, in two layers:

1. `floatdisf_impl` (`vcgen_sound_split` with cut points at the joins of the four
   searches): the bytecode computes `disfImpl`.
2. `disfImpl_eq`: `disfImpl x = ofInt64 x`, zero-extended: each side is `u64Bits_val`
   (`Float/FloatundisfMath.lean`) under its sign, and `|i64::MIN| = 2^63` is the halving path,
   which LLVM folded into the constant `0xdf000000`.

No vacuity: `floatdisf_not_wrong_post` refutes the post with the result plus one;
`floatdisf_faults` runs the input `-2^31` (every step of the upper search shifts) in the
kernel with 37 CUs: it runs out, so `floatdisf_not_cu37` refutes the bound 37.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.floatdisf`): the layer-1 proofs run on the code alone
(`Generated.Code.floatdisf.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Floatdisf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `__floatdisf` is a leaf: it stays in its slots and calls nothing. -/
theorem floatdisf_leaf : Generated.Code.floatdisf.LeafOk := by leaf_ok

/-- `floatdisfSpec` is not vacuous: a real call entry meets its `pre` and bound. -/
theorem floatdisfSpec_feasible (p : Program) (e : Nat) : floatdisfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The bytecode of `__floatdisf`: the sign and range tests, then each search's first step
(its exponent fields folded into constants) and `n32S8` / `n64S8`, or `i64::MIN`'s
constant. -/
def disfImpl (x : BitVec 64) : BitVec 64 :=
  if (-1#64).slt x then
    if 0x7fffffff#64 < x then
      if 0x7fffffffffff#64 < x then n64S8 x 1577058304#64
      else n64S8 (x <<< 16) 1442840576#64
    else
      if 0xffff#64 < x then n32S8 true x 1317011456#64
      else n32S8 true (x <<< 16) 1182793728#64
  else
    if 0x7fffffff#64 < -x then
      if (-x).slt 0#64 then 0xdf000000#64
      else if 0x7fffffffffff#64 < -x then n64S8 (-x) 3724541952#64
      else n64S8 ((-x) <<< 16) 3590324224#64
    else
      if 0xffff#64 < -x then n32S8 false (-x) 3464495104#64
      else n32S8 false ((-x) <<< 16) 3330277376#64

/-- `floatdisfSpec` with the post `r0 = disfImpl r1`: the bytecode is the transcription. -/
def floatdisfImplSpec : Spec :=
  { floatdisfSpec with post := fun s s' => s'.regs 0 = disfImpl (s.regs 1) }

/-- The cut points at the joins after each step of the four searches; the invariant: the
rest of the search, on `r1` (the value) and `r2` (the exponent field), gives the result.
The variant: the longest remaining path.

The last cut point, `e + 114`, is not part of `__floatdisf`: it is the slot right after its
last instruction, the `goto` at `e + 113`. `simp` simplifies the not-taken continuation of
a `goto` before it discards it (its path condition is `true = false`), which would execute
the next function symbolically; the cut point stops it there, with invariant `False` (so
its own obligation is vacuous), as in `Udivti3/Annot.lean`. -/
def disfAnnot (e : Nat) : Annot Generated.Code.floatdisf.prog where
  cuts := [e + 9, e + 12, e + 15, e + 18, e + 35, e + 38, e + 41, e + 44, e + 60, e + 65, e + 70, e + 75, e + 95, e + 100, e + 105, e + 110, e + 114]
  inv j :=
    if j = e + 9 then some fun s0 s => n32S8 false (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 12 then some fun s0 s => n32S4 false (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 15 then some fun s0 s => n32S2 false (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 18 then some fun s0 s => n32S1 false (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 35 then some fun s0 s => n32S8 true (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 38 then some fun s0 s => n32S4 true (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 41 then some fun s0 s => n32S2 true (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 44 then some fun s0 s => n32S1 true (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 60 then some fun s0 s => n64S8 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 65 then some fun s0 s => n64S4 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 70 then some fun s0 s => n64S2 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 75 then some fun s0 s => n64S1 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 95 then some fun s0 s => n64S8 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 100 then some fun s0 s => n64S4 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 105 then some fun s0 s => n64S2 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 110 then some fun s0 s => n64S1 (s.regs 1) (s.regs 2) = disfImpl (s0.regs 1)
    else if j = e + 114 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 9 then some fun _ _ => 21
    else if j = e + 12 then some fun _ _ => 18
    else if j = e + 15 then some fun _ _ => 15
    else if j = e + 18 then some fun _ _ => 12
    else if j = e + 35 then some fun _ _ => 24
    else if j = e + 38 then some fun _ _ => 21
    else if j = e + 41 then some fun _ _ => 18
    else if j = e + 44 then some fun _ _ => 15
    else if j = e + 60 then some fun _ _ => 27
    else if j = e + 65 then some fun _ _ => 23
    else if j = e + 70 then some fun _ _ => 19
    else if j = e + 75 then some fun _ _ => 15
    else if j = e + 95 then some fun _ _ => 28
    else if j = e + 100 then some fun _ _ => 24
    else if j = e + 105 then some fun _ _ => 20
    else if j = e + 110 then some fun _ _ => 16
    else if j = e + 114 then some fun _ _ => 0
    else none

/-- What closes a cut obligation once its paths are executed: the stage lemmas, then
`bv_omega` for the contradictory branch conditions. -/
macro "disf_close" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [n32S8_hi, n32S8_lo, n32S4_hi, n32S4_lo, n32S2_hi, n32S2_lo, n32S1_hi,
    n32S1_zero, n32S1_lo, n32S1_lo', n64S8_hi, n64S8_lo, n64S4_hi, n64S4_lo, n64S2_hi, n64S2_lo,
    n64S1_hi, n64S1_lo]
  all_goals bv_omega))

-- One obligation per theorem (`Sbpf.VcSplit`), one at a time, to bound the memory.
set_option Elab.async false

theorem disf_vc_entry :
    EntryVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec (disfAnnot 0) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp only [disfImpl]
  all_goals (repeat' split)
  all_goals first | (with_reducible rfl) | (simp_all; done) | bv_omega

theorem disf_vc_9 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 9) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_12 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 12) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_15 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 15) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_18 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 18) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_35 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 35) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_38 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 38) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_41 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 41) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_44 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 44) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_60 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 60) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_65 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 65) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_70 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 70) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_75 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 75) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_95 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 95) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_100 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 100) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_105 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 105) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

theorem disf_vc_110 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 110) := by
  vc_run [floatdisfImplSpec, floatdisfSpec, disfAnnot]
  disf_close

/-- The cut point after the function: its invariant is `False`. -/
theorem disf_vc_114 : CutVC Generated.Code.floatdisf.prog 0 floatdisfImplSpec
    (disfAnnot 0) (0 + 114) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, disfAnnot] at hinv

/-- Layer 1: the bytecode computes `disfImpl` within 38 CUs. -/
theorem floatdisf_impl_local : Satisfies Generated.Code.floatdisf.prog 0 floatdisfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, disfAnnot]; decide) @disf_vc_entry
    ⟨@disf_vc_9, @disf_vc_12, @disf_vc_15, @disf_vc_18, @disf_vc_35, @disf_vc_38, @disf_vc_41, @disf_vc_44, @disf_vc_60, @disf_vc_65, @disf_vc_70, @disf_vc_75, @disf_vc_95, @disf_vc_100, @disf_vc_105, @disf_vc_110, @disf_vc_114⟩

/-- `floatdisf_impl_local`, wherever a program holds the code. -/
theorem floatdisf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdisf) : Satisfies p e floatdisfImplSpec :=
  floatdisf_impl_local.at_leaf floatdisf_leaf h (by pc_free)

/-! ## Layer 2 -/

/-- `x.slt 0` is `2^63 ≤ x`. -/
theorem slt_zero_bit (x : BitVec 64) : x.slt 0#64 = decide (2 ^ 63 ≤ x.toNat) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond x]
  simp only [show (0#64).toInt = 0 from rfl]
  apply decide_eq_decide.2
  split <;> omega

/-- Layer 2: the transcription is the model. -/
theorem disfImpl_eq (x : BitVec 64) :
    disfImpl x = (Binary32.ofInt64 x).setWidth 64 := by
  have hx := x.isLt
  unfold Binary32.ofInt64
  rw [BitVec.toInt_eq_toNat_cond x]
  unfold disfImpl
  rw [neg_one_slt]
  by_cases hs : x.toNat < 2 ^ 63
  · -- nonnegative
    have h2 : 2 * x.toNat < 2 ^ 64 := by omega
    simp only [hs, decide_true, ite_true, h2, show ¬ ((x.toNat : Int) < 0) by omega, decide_false,
      Int.natAbs_natCast]
    by_cases h1 : 0x7fffffff#64 < x
    · have h1' : 0x7fffffff < x.toNat := h1
      rw [ite_eq_left h1]
      have : (if 0x7fffffffffff#64 < x then n64S8 x 1577058304#64 else n64S8 (x <<< 16) 1442840576#64) =
          n64Bits x 1577058304#64 := by unfold n64Bits; rfl
      rw [this, n64Bits_val false x _ rfl (by omega) hs]
    · have h1' : ¬ 0x7fffffff < x.toNat := h1
      rw [ite_eq_right h1]
      have : (if 0xffff#64 < x then n32S8 true x 1317011456#64 else n32S8 true (x <<< 16) 1182793728#64) =
          n32Bits true x 1317011456#64 := by unfold n32Bits; rfl
      rw [this]
      by_cases h0 : x.toNat = 0
      · have : x = 0#64 := BitVec.eq_of_toNat_eq h0
        subst this; decide
      · rw [n32Bits_val true false x _ rfl h0 (by omega)]
  · -- negative: `|i| = 2^64 - x`
    have h2 : ¬ 2 * x.toNat < 2 ^ 64 := by omega
    have hn : ((x.toNat : Int) - ((2 ^ 64 : Nat) : Int)).natAbs = 2 ^ 64 - x.toNat := by omega
    simp only [hs, decide_false, Bool.false_eq_true, ite_false, h2,
      show ((x.toNat : Int) - ((2 ^ 64 : Nat) : Int) < 0) by omega, decide_true, hn]
    have hy : (-x).toNat = 2 ^ 64 - x.toNat := by rw [BitVec.toNat_neg]; omega
    by_cases h1 : 0x7fffffff#64 < -x
    · have h1' : 0x7fffffff < (-x).toNat := h1
      rw [ite_eq_left h1, slt_zero_bit]
      by_cases hm : 2 ^ 63 ≤ (-x).toNat
      · -- `i64::MIN`
        rw [ite_eq_left (by simp only [decide_eq_true_eq]; exact hm)]
        have : x = 0x8000000000000000#64 := BitVec.eq_of_toNat_eq (by simp; omega)
        subst this; decide
      · rw [ite_eq_right (by simp only [decide_eq_true_eq]; exact hm)]
        have : (if 0x7fffffffffff#64 < -x then n64S8 (-x) 3724541952#64
            else n64S8 ((-x) <<< 16) 3590324224#64) = n64Bits (-x) 3724541952#64 := by
          unfold n64Bits; rfl
        rw [this, n64Bits_val true (-x) _ rfl (by omega) (by omega), hy]
    · have h1' : ¬ 0x7fffffff < (-x).toNat := h1
      rw [ite_eq_right h1]
      have : (if 0xffff#64 < -x then n32S8 false (-x) 3464495104#64
          else n32S8 false ((-x) <<< 16) 3330277376#64) = n32Bits false (-x) 3464495104#64 := by
        unfold n32Bits; rfl
      rw [this, n32Bits_val false true (-x) _ rfl (by omega) (by omega), hy]

/-- The semantics of `__floatdisf`, the same for every build. -/
def floatdisfSem : SemSpec := floatdisfSpec.sem

theorem floatdisf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdisf) :
    Verified p e (floatdisfSem.withBound floatdisfSpec.cuBound) :=
  show Verified p e floatdisfSpec from {
  sat := (floatdisf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatdisfImplSpec, floatdisfSpec] at h ⊢; rw [h, disfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (floatdisfSpec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatdisf` must meet `floatdisfSem`: this one does. -/
theorem floatdisf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdisf) : Correct p e floatdisfSem :=
  (floatdisf_verified_at p e h).correct

/-! ## No vacuity -/

/-- A concrete call at slot `e`: the input `-2^31` (result `0xcf000000`), 38 CUs. -/
def floatdisfWitnessAt (e : Nat) : State := argState e 38 0xffffffff80000000#64 0 0 0

def floatdisfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.ofInt64 (s.regs 1)).setWidth 64 + 1

theorem floatdisf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdisf) :
    ¬ Correct p e
      { floatdisfSem with post := floatdisfPostPlusOne } :=
  have hp : floatdisfSpec.pre (floatdisfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floatdisfSpec) (floatdisf_verified_at p e h).sat (floatdisf_verified_at p e h).cuIndep
    (floatdisfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatdisfSpec, floatdisfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 37 CUs the input `-2^31` (every step of the upper search shifts) runs out before
it returns. -/
theorem floatdisf_faults_local :
    (runRet Generated.Code.floatdisf.prog 300 (argState 0 37 0xffffffff80000000#64 0 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `floatdisf_faults_local`, wherever a program holds the code. -/
theorem floatdisf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdisf) :
    (runRet p 300 (argState e 37 0xffffffff80000000#64 0 0 0)).isFault =
      true :=
  runRet_at_leaf (s := argState 0 37 0xffffffff80000000#64 0 0 0) floatdisf_leaf h rfl
    (argState_frames _ _ _ _ _ _) rfl floatdisf_faults_local trivial

theorem floatdisf_not_cu37_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatdisf) :
    ¬ Satisfies p e { floatdisfSpec with cuBound := fun _ => 37 } :=
  Satisfies.refute_fault (argState e 37 0xffffffff80000000#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (floatdisf_faults_at p e h)

end Builtins.Float
