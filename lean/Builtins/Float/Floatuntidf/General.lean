import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Entry
import Builtins.Float.FromInt128.Math
import Builtins.Witness
import Builtins.Float.Floatuntidf.Spec
import Builtins.Correct
import Builtins.Generated.Code.Floatuntidf
import Builtins.Contains

/-!
# `__floatuntidf`: u128 to f64 (proved, for any program that holds its code)

ABI: the u128 in `r1` (low half) and `r2` (high half), as LLVM's callers pass it; the
result's bits in `r0`.

Contract: `r0 = ofNat128 (r2 ++ r1)`, the u128 rounded to the nearest f64, ties to even
(`0 ↦ +0`, always finite).

The bytecode (`e` its first slot, `src/float/fromi128.rs`'s `u128_bits::<52, 1085>`):

```
      if r2 != 0 goto HI
      r0 = 0 ; if r1 == 0 goto EXIT       ; 0 ↦ +0
      (the leading-zero search on lo: r2 = lo >> 32, or lo with r3 = 32; the steps by 16,
       8, 4, 2, 1 on r2 (joins e + 9, 12, 15, 18, 21), counting r3)
      r0 = 0x43d ; r1 <<= r3 ; goto TAIL
HI:   (the same search on hi, r4 the high word (joins e + 32, 35, 38, 41, 44))
      r5 = lo << n ; r4 = (r5 != 0)        ; the sticky bit
      r1 = (lo >> 1) >> (n ^ 63) | hi << n | r4 ; r0 = 0x47d
TAIL: (e + 59) r0 = ((r0 - n) << 52) + (r1 >> 11) + the round-to-nearest-even increment
      from r1 << 53 and the kept significand
EXIT: exit
```

Proof, in two layers:

1. `floatuntidf_impl` (`vcgen_sound_split` with cut points at the joins of both searches
   and at the tail `e + 59`): the bytecode computes `ftiImpl 52 0x43d 0x47d`
   (`Float/FromInt128/Impl.lean`).
2. `untidfImpl_eq`: that is `ofNat128` (`fti64_val`, `Float/FromInt128/Math.lean`: the
   search finds `63 - log2`, the window keeps the value's bits from `log2 hi + 1` up with a
   sticky bit, which rounds as the whole value does, and the tail rounds to nearest even).

No vacuity: `floatuntidf_not_wrong_post` refutes the post with the result plus one;
`floatuntidf_faults` runs `2^64` (every step of the high word's search, no sticky bit: 48
CUs) in the kernel with 47 CUs, so `floatuntidf_not_cu47` refutes the bound 47.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `floatuntidf` is a leaf: it stays in its slots and calls nothing. -/
theorem floatuntidf_leaf : Generated.Code.floatuntidf.LeafOk := by leaf_ok

theorem floatuntidfSpec_feasible (p : Program) (e : Nat) : floatuntidfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)


/-- `floatuntidfSpec` with the post `r0 = ftiImpl …`: the bytecode is the transcription. -/
def floatuntidfImplSpec : Spec :=
  { floatuntidfSpec with
    post := fun s s' => s'.regs 0 = ftiImpl 52 0x43d#64 0x47d#64 (s.regs 1) (s.regs 2) }

/-- The cut points at the joins of the search on the low half (`e + 9` … `e + 21`, `w = r2`,
`hi = 0`) and on the high half (`e + 32` … `e + 44`, `w = r4`), and the tail `e + 59`. The
invariant: the rest of `ftiImpl` on the live registers is the result; the variant: the
longest remaining path. -/
def untidfAnnot (e : Nat) : Annot Generated.Code.floatuntidf.prog where
  cuts := [e + 9, e + 12, e + 15, e + 18, e + 21, e + 32, e + 35, e + 38, e + 41, e + 44, e + 59]
  inv j :=
    if j = e + 9 then some fun s0 s =>
      ftiS16 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 12 then some fun s0 s =>
      ftiS8 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 15 then some fun s0 s =>
      ftiS4 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 18 then some fun s0 s =>
      ftiS2 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 21 then some fun s0 s =>
      ftiS1 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 32 then some fun s0 s =>
      ftiS16 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 35 then some fun s0 s =>
      ftiS8 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 38 then some fun s0 s =>
      ftiS4 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 41 then some fun s0 s =>
      ftiS2 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 44 then some fun s0 s =>
      ftiS1 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 59 then some fun s0 s =>
      ftiTail 52 (s.regs 1) (s.regs 3) (s.regs 0) = ftiImpl 52 0x43d#64 0x47d#64 (s0.regs 1) (s0.regs 2)
    else none
  variant j :=
    if j = e + 9 then some fun _ _ => 31
    else if j = e + 12 then some fun _ _ => 28
    else if j = e + 15 then some fun _ _ => 25
    else if j = e + 18 then some fun _ _ => 22
    else if j = e + 21 then some fun _ _ => 19
    else if j = e + 32 then some fun _ _ => 41
    else if j = e + 35 then some fun _ _ => 38
    else if j = e + 38 then some fun _ _ => 35
    else if j = e + 41 then some fun _ _ => 32
    else if j = e + 44 then some fun _ _ => 29
    else if j = e + 59 then some fun _ _ => 14
    else none

set_option Elab.async false

theorem untidf_vc_entry :
    EntryVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec (untidfAnnot 0) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [ftiImpl, ftiSearch]

theorem untidf_vc_9 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 9) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_12 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 12) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_15 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 15) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_18 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 18) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_21 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 21) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_32 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 32) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_35 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 35) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_38 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 38) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_41 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 41) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_44 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 44) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

theorem untidf_vc_59 : CutVC Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec
    (untidfAnnot 0) (0 + 59) := by
  vc_run [floatuntidfImplSpec, floatuntidfSpec, untidfAnnot]
  fti_close

/-- Layer 1: the bytecode computes `ftiImpl` within 48 CUs. -/
theorem floatuntidf_impl_local : Satisfies Generated.Code.floatuntidf.prog 0 floatuntidfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, untidfAnnot]; decide) @untidf_vc_entry
    ⟨@untidf_vc_9, @untidf_vc_12, @untidf_vc_15, @untidf_vc_18, @untidf_vc_21, @untidf_vc_32,
      @untidf_vc_35, @untidf_vc_38, @untidf_vc_41, @untidf_vc_44, @untidf_vc_59⟩

/-- `floatuntidf_impl_local`, wherever a program holds the code. -/
theorem floatuntidf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntidf) :
    Satisfies p e floatuntidfImplSpec :=
  floatuntidf_impl_local.at_leaf floatuntidf_leaf h (by pc_free)

/-! ## Layer 2 -/

/-- The transcription is the model, on all `2^128` inputs. -/
theorem untidfImpl_eq (lo hi : BitVec 64) :
    ftiImpl 52 0x43d#64 0x47d#64 lo hi = ofNat128 (hi ++ lo) := by
  unfold ofNat128
  rw [BitVec.toNat_append_eq_mul_add, (fti64_val false lo hi).2]
  simp [signBit]

/-- The semantics of `__floatuntidf`, the same for every build. -/
def floatuntidfSem : SemSpec := floatuntidfSpec.sem

theorem floatuntidf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntidf) :
    Verified p e (floatuntidfSem.withBound floatuntidfSpec.cuBound) :=
  show Verified p e floatuntidfSpec from {
  sat := (floatuntidf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatuntidfImplSpec, floatuntidfSpec] at h ⊢; rw [h, untidfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floatuntidfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatuntidf` must meet `floatuntidfSem`: this one does. -/
theorem floatuntidf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntidf) : Correct p e floatuntidfSem :=
  (floatuntidf_verified_at p e h).correct

/-! ## No vacuity -/

/-- A concrete call: `2^64` (`lo = 0`, `hi = 1`), 48 CUs. -/
def floatuntidfWitnessAt (e : Nat) : State := argState e 48 0#64 1#64 0 0

def floatuntidfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = ofNat128 (s.regs 2 ++ s.regs 1) + 1

theorem floatuntidf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntidf) :
    ¬ Correct p e
      { floatuntidfSem with post := floatuntidfPostPlusOne } :=
  have hp : floatuntidfSpec.pre (floatuntidfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floatuntidfSpec) (floatuntidf_verified_at p e h).sat (floatuntidf_verified_at p e h).cuIndep
    (floatuntidfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatuntidfSpec, floatuntidfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 47 CUs the input `2^64` (every step of the high word's search shifts, no sticky
bit) runs out before it returns. -/
theorem floatuntidf_faults_local :
    (runRet Generated.Code.floatuntidf.prog 300 (argState 0 47 0#64 1#64 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `floatuntidf_faults_local`, wherever a program holds the code. -/
theorem floatuntidf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntidf) :
    (runRet p 300 (argState e 47 0#64 1#64 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 47 0#64 1#64 0 0) floatuntidf_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    floatuntidf_faults_local trivial

theorem floatuntidf_not_cu47_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntidf) :
    ¬ Satisfies p e { floatuntidfSpec with cuBound := fun _ => 47 } :=
  Satisfies.refute_fault (argState e 47 0#64 1#64 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (floatuntidf_faults_at p e h)

end Builtins.Float
