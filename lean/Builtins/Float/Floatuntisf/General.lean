import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Entry
import Builtins.Float.FromInt128.Math
import Builtins.Witness
import Builtins.Float.Floatuntisf.Spec
import Builtins.Correct
import Builtins.Generated.Code.Floatuntisf
import Builtins.Contains

/-!
# `__floatuntisf`: u128 to f32 (proved, for any program that holds its code)

ABI: the u128 in `r1` (low half) and `r2` (high half), as LLVM's callers pass it; the
f32 result comes back zero-extended in `r0`.

Contract: `r0 = (Binary32.ofNat128 (r2 ++ r1)).setWidth 64`, the u128 rounded to the nearest
f32, ties to even (`0 ↦ +0`; `+∞` from `2^128 - 2^103`, as Rust's `as f32`).

The bytecode (`e` its first slot) is `__floatuntidf`'s with other constants
(`src/float/fromi128.rs`'s `u128_bits::<23, 189>`): the exponent bases `0xbd` (`hi = 0`) and
`0xfd`, the significand `top >> 40`, the dropped bits `top << 24`, and the exponent field
`<< 23`. A rounding carry from `2^128 - 2^103` up rolls the exponent field to `255`, the
infinity's bits.

Proof: as `Float/Floatuntidf.lean`, layer 1 against `ftiImpl 23 0xbd 0xfd` at the same cut
points, layer 2 `untisfImpl_eq` from `fti32_val` (which also bounds the result below
`2^31`, so its zero extension is the register).

No vacuity: `floatuntisf_not_wrong_post`, and `floatuntisf_not_cu47` (`2^64` with 47 CUs).
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `floatuntisf` is a leaf: it stays in its slots and calls nothing. -/
theorem floatuntisf_leaf : Generated.Code.floatuntisf.LeafOk := by leaf_ok

theorem floatuntisfSpec_feasible (p : Program) (e : Nat) : floatuntisfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)


/-- `floatuntisfSpec` with the post `r0 = ftiImpl …`: the bytecode is the transcription. -/
def floatuntisfImplSpec : Spec :=
  { floatuntisfSpec with
    post := fun s s' => s'.regs 0 = ftiImpl 23 0xbd#64 0xfd#64 (s.regs 1) (s.regs 2) }

/-- The cut points at the joins of the search on the low half (`e + 9` … `e + 21`, `w = r2`,
`hi = 0`) and on the high half (`e + 32` … `e + 44`, `w = r4`), and the tail `e + 59`. The
invariant: the rest of `ftiImpl` on the live registers is the result; the variant: the
longest remaining path. -/
def untisfAnnot (e : Nat) : Annot Generated.Code.floatuntisf.prog where
  cuts := [e + 9, e + 12, e + 15, e + 18, e + 21, e + 32, e + 35, e + 38, e + 41, e + 44, e + 59]
  inv j :=
    if j = e + 9 then some fun s0 s =>
      ftiS16 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 12 then some fun s0 s =>
      ftiS8 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 15 then some fun s0 s =>
      ftiS4 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 18 then some fun s0 s =>
      ftiS2 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 21 then some fun s0 s =>
      ftiS1 (ftiLoK 23 0xbd#64 (s.regs 1)) (s.regs 2) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 32 then some fun s0 s =>
      ftiS16 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 35 then some fun s0 s =>
      ftiS8 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 38 then some fun s0 s =>
      ftiS4 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 41 then some fun s0 s =>
      ftiS2 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 44 then some fun s0 s =>
      ftiS1 (ftiHiK 23 0xfd#64 (s.regs 1) (s.regs 2)) (s.regs 4) (s.regs 3) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
    else if j = e + 59 then some fun s0 s =>
      ftiTail 23 (s.regs 1) (s.regs 3) (s.regs 0) = ftiImpl 23 0xbd#64 0xfd#64 (s0.regs 1) (s0.regs 2)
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

theorem untisf_vc_entry :
    EntryVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec (untisfAnnot 0) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [ftiImpl, ftiSearch]

theorem untisf_vc_9 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 9) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_12 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 12) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_15 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 15) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_18 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 18) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_21 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 21) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_32 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 32) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_35 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 35) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_38 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 38) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_41 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 41) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_44 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 44) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

theorem untisf_vc_59 : CutVC Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec
    (untisfAnnot 0) (0 + 59) := by
  vc_run [floatuntisfImplSpec, floatuntisfSpec, untisfAnnot]
  fti_close

/-- Layer 1: the bytecode computes `ftiImpl` within 48 CUs. -/
theorem floatuntisf_impl_local : Satisfies Generated.Code.floatuntisf.prog 0 floatuntisfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, untisfAnnot]; decide) @untisf_vc_entry
    ⟨@untisf_vc_9, @untisf_vc_12, @untisf_vc_15, @untisf_vc_18, @untisf_vc_21, @untisf_vc_32,
      @untisf_vc_35, @untisf_vc_38, @untisf_vc_41, @untisf_vc_44, @untisf_vc_59⟩

/-- `floatuntisf_impl_local`, wherever a program holds the code. -/
theorem floatuntisf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntisf) :
    Satisfies p e floatuntisfImplSpec :=
  floatuntisf_impl_local.at_leaf floatuntisf_leaf h (by pc_free)

/-! ## Layer 2 -/

/-- The transcription is the model, zero-extended, on all `2^128` inputs. -/
theorem untisfImpl_eq (lo hi : BitVec 64) :
    ftiImpl 23 0xbd#64 0xfd#64 lo hi = (Binary32.ofNat128 (hi ++ lo)).setWidth 64 := by
  have hv := fti32_val false lo hi
  have hlt := hv.1
  unfold Binary32.ofNat128
  rw [BitVec.toNat_append_eq_mul_add, hv.2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Binary32.signBit, Bool.false_eq_true,
    ite_false, Nat.zero_add]
  omega

/-- The semantics of `__floatuntisf`, the same for every build. -/
def floatuntisfSem : SemSpec := floatuntisfSpec.sem

theorem floatuntisf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntisf) :
    Verified p e (floatuntisfSem.withBound floatuntisfSpec.cuBound) :=
  show Verified p e floatuntisfSpec from {
  sat := (floatuntisf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatuntisfImplSpec, floatuntisfSpec] at h ⊢; rw [h, untisfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floatuntisfSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatuntisf` must meet `floatuntisfSem`: this one does. -/
theorem floatuntisf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntisf) : Correct p e floatuntisfSem :=
  (floatuntisf_verified_at p e h).correct

/-! ## No vacuity -/

/-- A concrete call: `2^64` (`lo = 0`, `hi = 1`), 48 CUs. -/
def floatuntisfWitnessAt (e : Nat) : State := argState e 48 0#64 1#64 0 0

def floatuntisfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.ofNat128 (s.regs 2 ++ s.regs 1)).setWidth 64 + 1

theorem floatuntisf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntisf) :
    ¬ Correct p e
      { floatuntisfSem with post := floatuntisfPostPlusOne } :=
  have hp : floatuntisfSpec.pre (floatuntisfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floatuntisfSpec) (floatuntisf_verified_at p e h).sat (floatuntisf_verified_at p e h).cuIndep
    (floatuntisfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatuntisfSpec, floatuntisfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 47 CUs the input `2^64` (every step of the high word's search shifts, no sticky
bit) runs out before it returns. -/
theorem floatuntisf_faults_local :
    (runRet Generated.Code.floatuntisf.prog 300 (argState 0 47 0#64 1#64 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `floatuntisf_faults_local`, wherever a program holds the code. -/
theorem floatuntisf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntisf) :
    (runRet p 300 (argState e 47 0#64 1#64 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 47 0#64 1#64 0 0) floatuntisf_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    floatuntisf_faults_local trivial

theorem floatuntisf_not_cu47_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatuntisf) :
    ¬ Satisfies p e { floatuntisfSpec with cuBound := fun _ => 47 } :=
  Satisfies.refute_fault (argState e 47 0#64 1#64 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (floatuntisf_faults_at p e h)

end Builtins.Float
