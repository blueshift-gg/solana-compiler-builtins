import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FromInt128.Math
import Builtins.NoVacuity
import Builtins.Float.Floattidf.Spec
import Builtins.Correct

/-!
# `__floattidf`: i128 to f64 (proved)

ABI: the i128 in `r1` (low half) and `r2` (high half), as LLVM's callers pass it; the
result's bits in `r0`.

Contract: `r0 = ofInt128 (r2 ++ r1)`, the i128 rounded to the nearest f64, ties to even
(`0 ↦ +0`, always finite; `i128::MIN`'s magnitude `2^127` is exact).

The bytecode (`e = floattidfEntry`, `src/float/floattidf.rs`): the magnitude's halves in
`r1` and `r4` (for `hi < 0`: `-lo`, and `-hi - 1`, or `-hi` when `lo = 0`: `ftiAbsLo`,
`ftiAbsHi`), joining at `e + 7`; then `__floatuntidf`'s code on them (the low half's search
on `r4`, the high half's on `r5`), and at the end `r0 |= r2 & 2^63`, the sign of the input.

Proof: layer 1 (`floattidf_impl`) against `ftiSigned64`, with the cut points `e + 7`, the
joins of both searches and the tail `e + 66`, each invariant the rest of `ftiImpl` with
`r2`'s sign bit ORed in; layer 2 (`tidfImpl_eq`): `fti_abs` (the halves hold `|i|`),
`fti_neg` (the sign is `hi`'s top bit), and `fti64_val` under that sign (the magnitude's
bits are below `2^63`, so the OR adds the sign bit).

No vacuity: `floattidf_not_wrong_post`, and `floattidf_not_cu57`: `-2^64` (the negation
with a zero low half, then every step of the high word's search: 58 CUs) with 57 CUs.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

theorem floattidfSpec_feasible : floattidfSpec.Feasible Generated.program floattidfEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `floattidfSpec` with the post `r0 = ftiSigned64 r1 r2`: the bytecode is the
transcription. -/
def floattidfImplSpec : Spec :=
  { floattidfSpec with post := fun s s' => s'.regs 0 = ftiSigned64 (s.regs 1) (s.regs 2) }

/-- The cut points: `e + 7`, where the magnitude's halves (`r1`, `r4`) of both signs join;
the joins of the search on the low half (`e + 16` … `e + 28`, `w = r4`) and on the high
half (`e + 39` … `e + 51`, `w = r5`); and the tail `e + 66`. The invariant: the rest of
`ftiImpl` on the live registers, with `hi`'s (`r2`'s) sign ORed in, is the result; the
variant: the longest remaining path. -/
def tidfAnnot (e : Nat) : Annot Generated.program where
  cuts := [e + 7, e + 16, e + 19, e + 22, e + 25, e + 28, e + 39, e + 42, e + 45, e + 48, e + 51, e + 66]
  inv j :=
    if j = e + 7 then some fun s0 s =>
      ftiImpl 52 0x43d#64 0x47d#64 (s.regs 1) (s.regs 4) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 16 then some fun s0 s =>
      ftiS16 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 19 then some fun s0 s =>
      ftiS8 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 22 then some fun s0 s =>
      ftiS4 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 25 then some fun s0 s =>
      ftiS2 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 28 then some fun s0 s =>
      ftiS1 (ftiLoK 52 0x43d#64 (s.regs 1)) (s.regs 4) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 39 then some fun s0 s =>
      ftiS16 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 42 then some fun s0 s =>
      ftiS8 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 45 then some fun s0 s =>
      ftiS4 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 48 then some fun s0 s =>
      ftiS2 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 51 then some fun s0 s =>
      ftiS1 (ftiHiK 52 0x47d#64 (s.regs 1) (s.regs 4)) (s.regs 5) (s.regs 3) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else if j = e + 66 then some fun s0 s =>
      ftiTail 52 (s.regs 1) (s.regs 3) (s.regs 0) ||| (s.regs 2 &&& 0x8000000000000000#64) = ftiSigned64 (s0.regs 1) (s0.regs 2)
    else none
  variant j :=
    if j = e + 7 then some fun _ _ => 51
    else if j = e + 16 then some fun _ _ => 34
    else if j = e + 19 then some fun _ _ => 31
    else if j = e + 22 then some fun _ _ => 28
    else if j = e + 25 then some fun _ _ => 25
    else if j = e + 28 then some fun _ _ => 22
    else if j = e + 39 then some fun _ _ => 44
    else if j = e + 42 then some fun _ _ => 41
    else if j = e + 45 then some fun _ _ => 38
    else if j = e + 48 then some fun _ _ => 35
    else if j = e + 51 then some fun _ _ => 32
    else if j = e + 66 then some fun _ _ => 17
    else none

set_option Elab.async false

theorem tidf_vc_entry :
    EntryVC Generated.program floattidfEntry floattidfImplSpec (tidfAnnot floattidfEntry) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [ftiSigned64, ftiAbsLo, ftiAbsHi]

theorem tidf_vc_7 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 7) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close_abs

theorem tidf_vc_16 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 16) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_19 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 19) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_22 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 22) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_25 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 25) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_28 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 28) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_39 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 39) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_42 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 42) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_45 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 45) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_48 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 48) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_51 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 51) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

theorem tidf_vc_66 : CutVC Generated.program floattidfEntry floattidfImplSpec
    (tidfAnnot floattidfEntry) (floattidfEntry + 66) := by
  vc_run [floattidfImplSpec, floattidfSpec, floattidfEntry, tidfAnnot]
  fti_close

/-- Layer 1: the bytecode computes `ftiSigned64` within 58 CUs. -/
theorem floattidf_impl : Satisfies Generated.program floattidfEntry floattidfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, tidfAnnot]; decide) @tidf_vc_entry
    ⟨@tidf_vc_7, @tidf_vc_16, @tidf_vc_19, @tidf_vc_22, @tidf_vc_25, @tidf_vc_28, @tidf_vc_39, @tidf_vc_42, @tidf_vc_45, @tidf_vc_48, @tidf_vc_51, @tidf_vc_66⟩

/-! ## Layer 2 -/

/-- The transcription is the model, on all `2^128` inputs. -/
theorem tidfImpl_eq (lo hi : BitVec 64) :
    ftiSigned64 lo hi = ofInt128 (hi ++ lo) := by
  have hv := fti64_val (decide (2 ^ 63 ≤ hi.toNat)) (ftiAbsLo lo hi) (ftiAbsHi lo hi)
  have hlt := hv.1
  have hhx := hi.isLt
  unfold ofInt128 ftiSigned64
  rw [fti_neg, ← fti_abs, hv.2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
    fti_and_pow _ 63 hhx, BitVec.toNat_ofNat]
  generalize (ftiImpl 52 0x43d#64 0x47d#64 (ftiAbsLo lo hi) (ftiAbsHi lo hi)).toNat = x at hlt ⊢
  by_cases hs : 2 ^ 63 ≤ hi.toNat
  · simp only [hs, ite_true, decide_true, signBit]
    rw [Nat.or_two_pow_eq_add_of_lt hlt]
    omega
  · simp only [hs, ite_false, decide_false, signBit, Bool.false_eq_true, Nat.or_zero]
    omega

/-- The semantics of `__floattidf`, the same for every build. -/
def floattidfSem : SemSpec := floattidfSpec.sem

theorem floattidf_verified :
    Verified Generated.program floattidfEntry (floattidfSem.withBound floattidfSpec.cuBound) :=
  show Verified Generated.program floattidfEntry floattidfSpec from {
  sat := floattidf_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floattidfImplSpec, floattidfSpec] at h ⊢; rw [h, tidfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floattidfSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floattidf` must meet `floattidfSem`: this one does. -/
theorem floattidf_correct : Correct Generated.program floattidfEntry floattidfSem :=
  floattidf_verified.correct

/-! ## No vacuity -/

/-- A concrete call: `-2^64` (`lo = 0`, `hi = -1`), 58 CUs. -/
def floattidfWitness : State := argState floattidfEntry 58 0#64 0xffffffffffffffff#64 0 0

def floattidfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = ofInt128 (s.regs 2 ++ s.regs 1) + 1

theorem floattidf_not_wrong_post :
    ¬ Correct Generated.program floattidfEntry
      { floattidfSem with post := floattidfPostPlusOne } :=
  have hp : floattidfSpec.pre floattidfWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := floattidfSpec) floattidf_verified.sat floattidf_verified.cuIndep
    floattidfWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floattidfSpec, floattidfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 57 CUs the input `-2^64` (the negation with a zero low half, then every
step of the high word's search, no sticky bit) runs out before it returns. -/
theorem floattidf_faults :
    (runRet Generated.program 300
      (argState floattidfEntry 57 0#64 0xffffffffffffffff#64 0 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

theorem floattidf_not_cu57 :
    ¬ Satisfies Generated.program floattidfEntry { floattidfSpec with cuBound := fun _ => 57 } :=
  Satisfies.refute_fault (argState floattidfEntry 57 0#64 0xffffffffffffffff#64 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) floattidf_faults

end Builtins.Float
