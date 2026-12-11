import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FloatsidfMath
import Builtins.NoVacuity
import Builtins.Float.Floatsidf.Spec
import Builtins.Correct

/-!
# `__floatsidf`: i32 to f64 (proved)

ABI: the `i32` is the low half of `r1`; the result's bit pattern comes back in `r0`. The
upper half of `r1` is not read (`floatsidfSpec`): codegen's libcall sign-extends the
argument, but a Rust call through an `extern "C" fn(i32)` (the harness's, `w1 = *(u32 *)
(r10 - 0x14)`) zero-extends it, so callers disagree; the body sign-extends it itself.

Contract: `r0 = ofInt32 (low half of r1)`, the exact f64 of the `i32` (`0 ↦ +0`).

The bytecode (`e = floatsidfEntry`): `r1 <<= 32`, `r2 = r1 s>> 32` (the `i32`
sign-extended), then for `r2 ≥ 0` the binary search of `u32_bits` from the exponent base
`0x41d` (its first comparison on `r1 >> 32`, the same value; joins `e + 10`, `+ 13`,
`+ 16`, `+ 19`, then the zero test), and for `r2 < 0` a copy of it on `-r2` from the
base `0xc1d` (`e + 29`; the extra 2048 is the sign bit; no zero test; joins `e + 34`,
`+ 37`, `+ 40`, `+ 43`, then a jump back to `r0 = r2; exit`).

Proof, in two layers:

1. `floatsidf_impl` (`vcgen_tac` with cut points at the eight joins, each invariant
   saying that the remaining stage of `u32Bits` on the live registers is the result, and
   one at `e + 50` with invariant `False`, where the final `goto`'s dead fall-through stops):
   the bytecode computes `sidfImpl` (`FloatsidfMath.lean`).
2. `sidfImpl_eq`: `sidfImpl x = ofInt32 (x.setWidth 32)` for every `x`.

No vacuity: `floatsidf_not_wrong_post` refutes the post with the result plus one;
`floatsidf_faults` runs the input `1` (positive, every step shifts) in the kernel with 28
CUs: it runs out, so `floatsidf_not_cu28` refutes the bound 28. The negative path costs at most 28.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

theorem floatsidfSpec_feasible : floatsidfSpec.Feasible Generated.program floatsidfEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `floatsidfSpec` with the post `r0 = sidfImpl r1`: the bytecode is the transcription. -/
def floatsidfImplSpec : Spec :=
  { floatsidfSpec with post := fun s s' => s'.regs 0 = sidfImpl (s.regs 1) }

/-- The cut points at the joins after each step of either sign's search; the invariant:
the rest of the search on the live value (`r2`) and exponent (`r3`, or `r1` on the
negative path) gives the result. The variant: the longest remaining path. A last cut at
`e + 50` (after the last slot) has invariant `False`: the dead fall-through of the final
`goto` stops there instead of running into the next function. -/
def sidfAnnot (e : Nat) : Annot Generated.program where
  cuts := [e + 10, e + 13, e + 16, e + 19, e + 34, e + 37, e + 40, e + 43, e + 50]
  inv j :=
    if j = e + 10 then some fun s0 s => u32S8 true (s.regs 2) (s.regs 3) = sidfImpl (s0.regs 1)
    else if j = e + 13 then some fun s0 s => u32S4 true (s.regs 2) (s.regs 3) = sidfImpl (s0.regs 1)
    else if j = e + 16 then some fun s0 s => u32S2 true (s.regs 2) (s.regs 3) = sidfImpl (s0.regs 1)
    else if j = e + 19 then some fun s0 s => u32S1 true (s.regs 2) (s.regs 3) = sidfImpl (s0.regs 1)
    else if j = e + 34 then some fun s0 s => u32S8 false (s.regs 2) (s.regs 1) = sidfImpl (s0.regs 1)
    else if j = e + 37 then some fun s0 s => u32S4 false (s.regs 2) (s.regs 1) = sidfImpl (s0.regs 1)
    else if j = e + 40 then some fun s0 s => u32S2 false (s.regs 2) (s.regs 1) = sidfImpl (s0.regs 1)
    else if j = e + 43 then some fun s0 s => u32S1 false (s.regs 2) (s.regs 1) = sidfImpl (s0.regs 1)
    else if j = e + 50 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 10 then some fun _ _ => 19 else if j = e + 13 then some fun _ _ => 16
    else if j = e + 16 then some fun _ _ => 13 else if j = e + 19 then some fun _ _ => 10
    else if j = e + 34 then some fun _ _ => 18 else if j = e + 37 then some fun _ _ => 15
    else if j = e + 40 then some fun _ _ => 12 else if j = e + 43 then some fun _ _ => 9
    else if j = e + 50 then some fun _ _ => 0
    else none

/-- Layer 1: the bytecode computes `sidfImpl` within 29 CUs. -/
theorem floatsidf_impl : Satisfies Generated.program floatsidfEntry floatsidfImplSpec := by
  vcgen_unfold (a := sidfAnnot floatsidfEntry)
    [floatsidfImplSpec, floatsidfSpec, floatsidfEntry, sidfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first
    | (simp_all [u32S8_hi, u32S8_lo, u32S4_hi, u32S4_lo, u32S2_hi, u32S2_lo, u32S1_hi,
        u32S1_zero, u32S1_lo, u32S1_lo']; done)
    | simp_all [sidfImpl, u32Bits_hi, u32Bits_lo, ← BitVec.not_lt]

/-- The semantics of `__floatsidf`, the same for every build. -/
def floatsidfSem : SemSpec := floatsidfSpec.sem

theorem floatsidf_verified :
    Verified Generated.program floatsidfEntry (floatsidfSem.withBound floatsidfSpec.cuBound) :=
  show Verified Generated.program floatsidfEntry floatsidfSpec from {
  sat := floatsidf_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatsidfImplSpec, floatsidfSpec] at h ⊢; rw [h, sidfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floatsidfSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatsidf` must meet `floatsidfSem`: this one does. -/
theorem floatsidf_correct : Correct Generated.program floatsidfEntry floatsidfSem :=
  floatsidf_verified.correct

/-! ## No vacuity -/

/-- A concrete call: the input `1` (result `1.0`), 29 CUs. -/
def floatsidfWitness : State := argState floatsidfEntry 29 1#64 0 0 0

def floatsidfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = ofInt32 ((s.regs 1).setWidth 32) + 1

theorem floatsidf_not_wrong_post :
    ¬ Correct Generated.program floatsidfEntry
      { floatsidfSem with post := floatsidfPostPlusOne } :=
  have hp : floatsidfSpec.pre floatsidfWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := floatsidfSpec) floatsidf_verified.sat floatsidf_verified.cuIndep
    floatsidfWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatsidfSpec, floatsidfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 28 CUs the input `1` (positive, every step shifts) runs out before it returns. -/
theorem floatsidf_faults : (runRet Generated.program 300 (argState floatsidfEntry 28 1#64 0 0 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

theorem floatsidf_not_cu28 :
    ¬ Satisfies Generated.program floatsidfEntry { floatsidfSpec with cuBound := fun _ => 28 } :=
  Satisfies.refute_fault (argState floatsidfEntry 28 1#64 0 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) floatsidf_faults

end Builtins.Float
