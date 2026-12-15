import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Entry
import Builtins.Float.F32Conv
import Builtins.Witness
import Builtins.Generated.Code.Floatsisf
import Builtins.Contains
import Builtins.Float.Floatsisf.Spec
import Builtins.Correct

/-!
# `__floatsisf`: i32 to f32 (proved, for any program that holds its code)

ABI: the i32 is the low half of `r1` (codegen's callers sign-extend it, a Rust call through
an `extern "C" fn(i32)` need not; the spec reads only the low half), the f32 result comes
back zero-extended in `r0`.

The bytecode (`e` the slot from which a program holds `Builtins.Generated.Code.floatsisf`, `src/float/floatsisf.rs` with `u32_bits` inlined twice):

```
      r1 <<= 32                       ; k: the i32 on top, its sign the register's
      if r1 s> -1 goto POS
      r2 = 2^31 + (157 << 23) ll      ; negative: the sign bit and the exponent field
      r1 = -r1                        ; |i| · 2^32
      r0 = r1 ; r0 >>= 32             ; x = |i|
      r3 = 2^48 - 1 ll
      if r1 > r3 goto e+14            ; x > 0xffff
      r2 = 2^31 + (141 << 23) ll ; r1 >>= 16 ; r0 = r1      ; x << 16
e+14: (the steps by 8, 4, 2, 1 of `u32_bits` on r0, r2, without the zero test)
      (the tail) ; exit
POS:  r2 = r1 ; r2 >>= 32 ; r3 = 157 << 23
      r1 >>= 32
      if r1 > 0xffff goto e+41 ; r3 = 141 << 23 ; r2 <<= 16
e+41: (the steps by 8, 4, 2, 1 on r2, r3, with the zero test) (the tail) ; exit
```

Contract: `r0` is the binary32 rounding (nearest, ties to even) of the i32 in the low half
of `r1` (`Binary32.ofInt32`), zero-extended.

Proof, in two layers:

1. `floatsisf_impl` (`vcgen_tac` with cut points at the joins of both chains, `e + 14`,
   `+ 17`, `+ 20`, `+ 23` and `e + 41`, `+ 44`, `+ 47`, `+ 50`): the bytecode computes
   `sisfImpl`.
2. `sisfImpl_eq`: `sisfImpl x = ofInt32 (low half of x)`, zero-extended: each chain is
   `n32Bits` (`Float/F32Conv.lean`) of `|i|` under its sign (`n32Bits_val`).

No vacuity: `floatsisf_not_wrong_post` refutes the post with the result plus one;
`floatsisf_faults` runs the input `1` (every step shifts) in the kernel with 32 CUs: it
runs out, so `floatsisf_not_cu32` refutes the bound 32.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.floatsisf`): the layer-1 proofs run on the code alone
(`Generated.Code.floatsisf.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Floatsisf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `__floatsisf` is a leaf: it stays in its slots and calls nothing. -/
theorem floatsisf_leaf : Generated.Code.floatsisf.LeafOk := by leaf_ok

/-- `floatsisfSpec` is not vacuous: a real call entry meets its `pre` and bound. -/
theorem floatsisfSpec_feasible (p : Program) (e : Nat) : floatsisfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The bytecode of `__floatsisf`: the sign test, then each chain's first step (its
exponent fields folded into constants) and `n32S8`. -/
def sisfImpl (x : BitVec 64) : BitVec 64 :=
  if (-1#64).slt (x <<< 32) then
    if 0xffff#64 < x <<< 32 >>> 32 then n32S8 true (x <<< 32 >>> 32) 1317011456#64
    else n32S8 true (x <<< 32 >>> 32 <<< 16) 1182793728#64
  else
    if 0xffffffffffff#64 < -(x <<< 32) then n32S8 false ((-(x <<< 32)) >>> 32) 3464495104#64
    else n32S8 false ((-(x <<< 32)) >>> 16) 3330277376#64

/-- `floatsisfSpec` with the post `r0 = sisfImpl r1`: the bytecode is the transcription. -/
def floatsisfImplSpec : Spec :=
  { floatsisfSpec with post := fun s s' => s'.regs 0 = sisfImpl (s.regs 1) }

/-- The cut points at the joins after each step of both chains; the invariant: the rest
of the binary search gives the result (the negative chain keeps the value in `r0` and the
exponent field in `r2`, the positive one in `r2` and `r3`). The variant: the longest
remaining path. -/
def sisfAnnot (e : Nat) : Annot Generated.Code.floatsisf.prog where
  cuts := [e + 14, e + 17, e + 20, e + 23, e + 41, e + 44, e + 47, e + 50, e + 64]
  inv j :=
    if j = e + 14 then some fun s0 s => n32S8 false (s.regs 0) (s.regs 2) = sisfImpl (s0.regs 1)
    else if j = e + 17 then some fun s0 s => n32S4 false (s.regs 0) (s.regs 2) = sisfImpl (s0.regs 1)
    else if j = e + 20 then some fun s0 s => n32S2 false (s.regs 0) (s.regs 2) = sisfImpl (s0.regs 1)
    else if j = e + 23 then some fun s0 s => n32S1 false (s.regs 0) (s.regs 2) = sisfImpl (s0.regs 1)
    else if j = e + 41 then some fun s0 s => n32S8 true (s.regs 2) (s.regs 3) = sisfImpl (s0.regs 1)
    else if j = e + 44 then some fun s0 s => n32S4 true (s.regs 2) (s.regs 3) = sisfImpl (s0.regs 1)
    else if j = e + 47 then some fun s0 s => n32S2 true (s.regs 2) (s.regs 3) = sisfImpl (s0.regs 1)
    else if j = e + 50 then some fun s0 s => n32S1 true (s.regs 2) (s.regs 3) = sisfImpl (s0.regs 1)
    else if j = e + 64 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 14 then some fun _ _ => 20 else if j = e + 17 then some fun _ _ => 17
    else if j = e + 20 then some fun _ _ => 14 else if j = e + 23 then some fun _ _ => 11
    else if j = e + 41 then some fun _ _ => 24 else if j = e + 44 then some fun _ _ => 21
    else if j = e + 47 then some fun _ _ => 18 else if j = e + 50 then some fun _ _ => 15
    else if j = e + 64 then some fun _ _ => 0
    else none

/-- What closes each obligation once its paths are executed: the stage lemmas, then
`bv_omega` for the contradictory branch conditions. -/
macro "sisf_close" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [n32S8_hi, n32S8_lo, n32S4_hi, n32S4_lo,
    n32S2_hi, n32S2_lo, n32S1_hi, n32S1_zero, n32S1_lo, n32S1_lo']
  all_goals bv_omega))

-- One obligation per theorem (`Sbpf.VcSplit`), one at a time: in one theorem they peak
-- above 4 GB.
set_option Elab.async false

theorem sisf_vc_entry :
    EntryVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec (sisfAnnot 0) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [sisfImpl]
  all_goals bv_omega

theorem sisf_vc_14 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 14) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

theorem sisf_vc_17 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 17) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

theorem sisf_vc_20 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 20) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

theorem sisf_vc_23 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 23) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

theorem sisf_vc_41 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 41) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

theorem sisf_vc_44 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 44) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

theorem sisf_vc_47 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 47) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

theorem sisf_vc_50 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 50) := by
  vc_run [floatsisfImplSpec, floatsisfSpec, sisfAnnot]
  sisf_close

/-- The cut point after the function, past its last `goto` (`e + 63`): its invariant
is `False`, so that the symbolic run of the `goto`'s dead fall-through stops there instead
of executing the next function. -/
theorem sisf_vc_64 : CutVC Generated.Code.floatsisf.prog 0 floatsisfImplSpec
    (sisfAnnot 0) (0 + 64) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, sisfAnnot] at hinv

/-- Layer 1: the bytecode computes `sisfImpl` within 33 CUs. -/
theorem floatsisf_impl_local : Satisfies Generated.Code.floatsisf.prog 0 floatsisfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, sisfAnnot]; decide) @sisf_vc_entry
    ⟨@sisf_vc_14, @sisf_vc_17, @sisf_vc_20, @sisf_vc_23, @sisf_vc_41, @sisf_vc_44, @sisf_vc_47,
      @sisf_vc_50, @sisf_vc_64⟩

/-- `floatsisf_impl_local`, wherever a program holds the code. -/
theorem floatsisf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatsisf) : Satisfies p e floatsisfImplSpec :=
  floatsisf_impl_local.at_leaf floatsisf_leaf h (by pc_free)

/-! ## Layer 2 -/

/-- The i32 in the low half, as an integer: its magnitude and sign. -/
theorem toInt_setWidth32 (x : BitVec 64) :
    (x.setWidth 32).toInt = if x.toNat % 2 ^ 32 < 2 ^ 31 then ((x.toNat % 2 ^ 32 : Nat) : Int)
      else ((x.toNat % 2 ^ 32 : Nat) : Int) - 2 ^ 32 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth]
  split <;> split <;> first | rfl | omega

/-- Layer 2: the transcription is the model. -/
theorem sisfImpl_eq (x : BitVec 64) :
    sisfImpl x = (Binary32.ofInt32 (x.setWidth 32)).setWidth 64 := by
  have hk : (x <<< 32).toNat = x.toNat % 2 ^ 32 * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_right]
  have hz := zext32_toNat' x
  have ha := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  unfold Binary32.ofInt32
  rw [toInt_setWidth32]
  generalize ha' : x.toNat % 2 ^ 32 = a at hk hz ha
  have hslt : (-1#64).slt (x <<< 32) = decide (a < 2 ^ 31) := by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond (x <<< 32), hk]
    simp only [show (-1#64).toInt = -1 from rfl]
    apply decide_eq_decide.2
    split <;> omega
  unfold sisfImpl
  rw [hslt]
  by_cases h : a < 2 ^ 31
  · -- nonnegative: the unsigned chain of `|i| = a`
    simp only [h, decide_true, ite_true, show ¬ ((a : Int) < 0) by omega, decide_false,
      Int.natAbs_natCast]
    have h1 : (if 0xffff#64 < x <<< 32 >>> 32 then n32S8 true (x <<< 32 >>> 32) 1317011456#64
        else n32S8 true (x <<< 32 >>> 32 <<< 16) 1182793728#64) =
        n32Bits true (x <<< 32 >>> 32) 1317011456#64 := by unfold n32Bits; rfl
    rw [h1]
    by_cases h0 : a = 0
    · have : x <<< 32 >>> 32 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz, h0]; rfl)
      rw [this, h0]; decide
    · rw [n32Bits_val true false _ _ rfl (by omega) (by omega), hz]
  · -- negative: the chain of `|i| = 2^32 - a` under the sign
    simp only [h, decide_false, ite_false, Bool.false_eq_true,
      show ((a : Int) - 2 ^ 32 < 0) by omega, decide_true]
    have hneg : (-(x <<< 32)).toNat = (2 ^ 32 - a) * 2 ^ 32 := by
      rw [BitVec.toNat_neg, hk]; omega
    have hw : ((-(x <<< 32)) >>> 32).toNat = 2 ^ 32 - a := by
      rw [BitVec.toNat_ushiftRight, hneg, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide)]
    have h1 : (if 0xffffffffffff#64 < -(x <<< 32) then n32S8 false ((-(x <<< 32)) >>> 32) 3464495104#64
        else n32S8 false ((-(x <<< 32)) >>> 16) 3330277376#64) =
        n32Bits false ((-(x <<< 32)) >>> 32) 3464495104#64 := by
      unfold n32Bits
      have hc : 0xffffffffffff#64 < -(x <<< 32) ↔ 0xffff#64 < (-(x <<< 32)) >>> 32 := by
        rw [BitVec.lt_def, BitVec.lt_def, hneg, hw]; simp only [BitVec.toNat_ofNat]; omega
      by_cases hc' : 0xffff#64 < (-(x <<< 32)) >>> 32
      · rw [ite_eq_left (hc.2 hc'), ite_eq_left hc']
      · rw [ite_eq_right (mt hc.1 hc'), ite_eq_right hc']
        have : (-(x <<< 32)) >>> 16 = (-(x <<< 32)) >>> 32 <<< 16 := by
          apply BitVec.eq_of_toNat_eq
          have : ¬ 0xffff < 2 ^ 32 - a := by
            have := hc'; rw [BitVec.lt_def, hw] at this; simpa using this
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, hw, hneg, Nat.shiftRight_eq_div_pow,
            Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
          rw [show (2 : Nat) ^ 32 = 2 ^ 16 * 2 ^ 16 by decide, ← Nat.mul_assoc,
            Nat.mul_div_cancel _ (by decide)]
        rw [this]; rfl
    have hn : ((a : Int) - 2 ^ 32).natAbs = 2 ^ 32 - a := by omega
    rw [h1, n32Bits_val false true _ _ rfl (by omega) (by omega), hw, hn]

/-- The semantics of `__floatsisf`, the same for every build. -/
def floatsisfSem : SemSpec := floatsisfSpec.sem

theorem floatsisf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatsisf) :
    Verified p e (floatsisfSem.withBound floatsisfSpec.cuBound) :=
  show Verified p e floatsisfSpec from {
  sat := (floatsisf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatsisfImplSpec, floatsisfSpec] at h ⊢; rw [h, sisfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (floatsisfSpec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatsisf` must meet `floatsisfSem`: this one does. -/
theorem floatsisf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatsisf) : Correct p e floatsisfSem :=
  (floatsisf_verified_at p e h).correct

/-! ## No vacuity -/

/-- A concrete call at slot `e`: the input `1` (result `1.0`), 33 CUs. -/
def floatsisfWitnessAt (e : Nat) : State := argState e 33 1#64 0 0 0

def floatsisfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.ofInt32 ((s.regs 1).setWidth 32)).setWidth 64 + 1

theorem floatsisf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatsisf) :
    ¬ Correct p e
      { floatsisfSem with post := floatsisfPostPlusOne } :=
  have hp : floatsisfSpec.pre (floatsisfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floatsisfSpec) (floatsisf_verified_at p e h).sat (floatsisf_verified_at p e h).cuIndep
    (floatsisfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatsisfSpec, floatsisfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 32 CUs the input `1` (every step shifts) runs out before it returns. -/
theorem floatsisf_faults_local :
    (runRet Generated.Code.floatsisf.prog 300 (argState 0 32 1#64 0 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `floatsisf_faults_local`, wherever a program holds the code. -/
theorem floatsisf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatsisf) :
    (runRet p 300 (argState e 32 1#64 0 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 32 1#64 0 0 0) floatsisf_leaf h rfl
    (argState_frames _ _ _ _ _ _) rfl floatsisf_faults_local trivial

theorem floatsisf_not_cu32_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatsisf) :
    ¬ Satisfies p e { floatsisfSpec with cuBound := fun _ => 32 } :=
  Satisfies.refute_fault (argState e 32 1#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (floatsisf_faults_at p e h)

end Builtins.Float
