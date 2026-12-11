import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FromInt128.Math
import Builtins.NoVacuity
import Builtins.Float.Floattisf.Spec
import Builtins.Correct

/-!
# `__floattisf`: i128 to f32 (proved)

ABI: the i128 in `r1` (low half) and `r2` (high half), as LLVM's callers pass it; the
f32 result comes back zero-extended in `r0`.

Contract: `r0 = (Binary32.ofInt128 (r2 ++ r1)).setWidth 64`, the i128 rounded to the
nearest f32, ties to even (`0 ↦ +0`, always finite: an i128's magnitude is at most
`2^127`).

The bytecode (`e = floattisfEntry`) is `__floattidf`'s with `__floatuntisf`'s constants,
and the sign moved to bit 31: `r0 |= (r2 >> 32) & 2^31`.

Proof: as `Float/Floattidf.lean`, against `ftiSigned32`, with `fti32_val`.

No vacuity: `floattisf_not_wrong_post`, and `floattisf_not_cu58`: `-2^64` with 58 CUs.
-/

namespace Builtins.Float

open Sbpf Ieee754

theorem floattisfSpec_feasible : floattisfSpec.Feasible Generated.program floattisfEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `floattisfSpec` with the post `r0 = ftiSigned32 r1 r2`: the bytecode is the
transcription. -/
def floattisfImplSpec : Spec :=
  { floattisfSpec with post := fun s s' => s'.regs 0 = ftiSigned32 (s.regs 1) (s.regs 2) }

/-- The cut points: `e + 7`, where the magnitude's halves (`r1`, `r4`) of both signs join;
the joins of the search on the low half (`e + 16` … `e + 28`, `w = r4`) and on the high
half (`e + 39` … `e + 51`, `w = r5`); and the tail `e + 66`. The invariant: the rest of
`ftiImpl` on the live registers, with `hi`'s (`r2`'s) sign ORed in, is the result; the
variant: the longest remaining path. -/
def tisfAnnot (e : Nat) : Annot Generated.program where
  cuts := [e + 7, e + 16, e + 19, e + 22, e + 25, e + 28, e + 39, e + 42, e + 45, e + 48, e + 51, e + 66]
  inv j :=
    if j = e + 7 then some fun s0 s =>
      ftiImpl 23 0xbd#64 0xfd#64 (s.regs 1) (s.regs 4) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 16 then some fun s0 s =>
      ftiS16 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 19 then some fun s0 s =>
      ftiS8 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 22 then some fun s0 s =>
      ftiS4 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 25 then some fun s0 s =>
      ftiS2 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 28 then some fun s0 s =>
      ftiS1 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 39 then some fun s0 s =>
      ftiS16 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 42 then some fun s0 s =>
      ftiS8 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 45 then some fun s0 s =>
      ftiS4 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 48 then some fun s0 s =>
      ftiS2 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 51 then some fun s0 s =>
      ftiS1 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else if j = e + 66 then some fun s0 s =>
      ftiTail 23 (s.regs 1) (s.regs 3) (s.regs 0) ||| (s.regs 2 >>> 32 &&& 0x80000000#64) = ftiSigned32 (s0.regs 1) (s0.regs 2)
    else none
  variant j :=
    if j = e + 7 then some fun _ _ => 52
    else if j = e + 16 then some fun _ _ => 35
    else if j = e + 19 then some fun _ _ => 32
    else if j = e + 22 then some fun _ _ => 29
    else if j = e + 25 then some fun _ _ => 26
    else if j = e + 28 then some fun _ _ => 23
    else if j = e + 39 then some fun _ _ => 45
    else if j = e + 42 then some fun _ _ => 42
    else if j = e + 45 then some fun _ _ => 39
    else if j = e + 48 then some fun _ _ => 36
    else if j = e + 51 then some fun _ _ => 33
    else if j = e + 66 then some fun _ _ => 18
    else none

set_option Elab.async false

theorem tisf_vc_entry :
    EntryVC Generated.program floattisfEntry floattisfImplSpec (tisfAnnot floattisfEntry) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [ftiSigned32, ftiAbsLo, ftiAbsHi]

theorem tisf_vc_7 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 7) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close_abs

theorem tisf_vc_16 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 16) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_19 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 19) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_22 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 22) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_25 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 25) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_28 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 28) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_39 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 39) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_42 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 42) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_45 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 45) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_48 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 48) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_51 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 51) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

theorem tisf_vc_66 : CutVC Generated.program floattisfEntry floattisfImplSpec
    (tisfAnnot floattisfEntry) (floattisfEntry + 66) := by
  vc_run [floattisfImplSpec, floattisfSpec, floattisfEntry, tisfAnnot]
  fti_close

/-- Layer 1: the bytecode computes `ftiSigned32` within 59 CUs. -/
theorem floattisf_impl : Satisfies Generated.program floattisfEntry floattisfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, tisfAnnot]; decide) @tisf_vc_entry
    ⟨@tisf_vc_7, @tisf_vc_16, @tisf_vc_19, @tisf_vc_22, @tisf_vc_25, @tisf_vc_28, @tisf_vc_39, @tisf_vc_42, @tisf_vc_45, @tisf_vc_48, @tisf_vc_51, @tisf_vc_66⟩

/-! ## Layer 2 -/

/-- The transcription is the model, on all `2^128` inputs. -/
theorem tisfImpl_eq (lo hi : BitVec 64) :
    ftiSigned32 lo hi = (Binary32.ofInt128 (hi ++ lo)).setWidth 64 := by
  have hv := fti32_val (decide (2 ^ 63 ≤ hi.toNat)) (ftiAbsLo lo hi) (ftiAbsHi lo hi)
  have hlt := hv.1
  have hhx := hi.isLt
  unfold Binary32.ofInt128 ftiSigned32
  rw [fti_neg, ← fti_abs, hv.2]
  have hq : hi.toNat / 2 ^ 32 < 2 ^ (31 + 1) := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x80000000#64).toNat = 2 ^ 31 from rfl,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, fti_and_pow _ 31 hq,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  generalize (ftiImpl 23 0xbd#64 0xfd#64 (ftiAbsLo lo hi) (ftiAbsHi lo hi)).toNat = x at hlt ⊢
  by_cases hs : 2 ^ 63 ≤ hi.toNat
  · have hs' : 2 ^ 31 ≤ hi.toNat / 2 ^ 32 := by omega
    simp only [hs, hs', ite_true, decide_true, Binary32.signBit]
    rw [Nat.or_two_pow_eq_add_of_lt hlt]
    omega
  · have hs' : ¬ 2 ^ 31 ≤ hi.toNat / 2 ^ 32 := by omega
    simp only [hs, hs', ite_false, decide_false, Binary32.signBit, Bool.false_eq_true, Nat.or_zero]
    omega

/-- The semantics of `__floattisf`, the same for every build. -/
def floattisfSem : SemSpec := floattisfSpec.sem

theorem floattisf_verified :
    Verified Generated.program floattisfEntry (floattisfSem.withBound floattisfSpec.cuBound) :=
  show Verified Generated.program floattisfEntry floattisfSpec from {
  sat := floattisf_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floattisfImplSpec, floattisfSpec] at h ⊢; rw [h, tisfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floattisfSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floattisf` must meet `floattisfSem`: this one does. -/
theorem floattisf_correct : Correct Generated.program floattisfEntry floattisfSem :=
  floattisf_verified.correct

/-! ## No vacuity -/

/-- A concrete call: `-2^64` (`lo = 0`, `hi = -1`), 59 CUs. -/
def floattisfWitness : State := argState floattisfEntry 59 0#64 0xffffffffffffffff#64 0 0

def floattisfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.ofInt128 (s.regs 2 ++ s.regs 1)).setWidth 64 + 1

theorem floattisf_not_wrong_post :
    ¬ Correct Generated.program floattisfEntry
      { floattisfSem with post := floattisfPostPlusOne } :=
  have hp : floattisfSpec.pre floattisfWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := floattisfSpec) floattisf_verified.sat floattisf_verified.cuIndep
    floattisfWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floattisfSpec, floattisfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 58 CUs the input `-2^64` (the negation with a zero low half, then every
step of the high word's search, no sticky bit) runs out before it returns. -/
theorem floattisf_faults :
    (runRet Generated.program 300
      (argState floattisfEntry 58 0#64 0xffffffffffffffff#64 0 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

theorem floattisf_not_cu58 :
    ¬ Satisfies Generated.program floattisfEntry { floattisfSpec with cuBound := fun _ => 58 } :=
  Satisfies.refute_fault (argState floattisfEntry 58 0#64 0xffffffffffffffff#64 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) floattisf_faults

end Builtins.Float
