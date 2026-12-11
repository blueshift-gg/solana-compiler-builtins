import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FloatunsidfMath
import Builtins.NoVacuity
import Builtins.Float.Floatunsidf.Spec
import Builtins.Correct

/-!
# `__floatunsidf`: u32 to f64 (proved)

ABI: the `u32` is the low half of `r1`; the result's bit pattern comes back in `r0`. The
upper half of `r1` is not read (`floatunsidfSpec`): the harness's caller loads the
argument with `w1 = *(u32 *)(r10 - 0x14)` (zero-extended), codegen's libcall
zero-extends it too, but nothing promises it, and the body zero-extends again.

Contract: `r0 = ofNat32 (low half of r1)`, the exact f64 of the `u32` (`0 ↦ +0`).

The bytecode (`e = floatunsidfEntry`, `src/float/floatunsidf.rs`'s `u32_bits` inlined):

```
      r2 = 0x41d                      ; e = 1053
      r1 <<= 32 ; r1 >>= 32           ; x = low half, zero-extended
      if r1 > 0xffff goto +2          ; e + 6
      r2 = 0x40d ; r1 <<= 16
e+6:  if r1 > 0xffffff goto +2 ; r2 += -8 ; r1 <<= 8
e+9:  if r1 > 0xfffffff goto +2 ; r2 += -4 ; r1 <<= 4
e+12: if r1 > 0x3fffffff goto +2 ; r2 += -2 ; r1 <<= 2
e+15: if r1 > 0x7fffffff goto +4
      r0 = 0 ; if r1 == 0 goto EXIT   ; only `x = 0` gets here with `x = 0`
      r2 += -1 ; r1 <<= 1
      r2 <<= 52 ; r1 <<= 21 ; r1 += r2 ; r0 = r1
EXIT: exit
```

A binary search normalizes `x` to bit 31, lowering the biased exponent `e` with each
shift; bit 31 lands on bit 52 of `x << 21` and adds the implicit one to the exponent
field. The conversion is exact (32 significant bits at most).

Proof, in two layers:

1. `floatunsidf_impl` (`vcgen_tac` with cut points at the joins `e + 6`, `+ 9`, `+ 12`,
   `+ 15`, each invariant saying that the remaining stage of `u32Bits` on `r1`, `r2` is
   the result): the bytecode computes `unsidfImpl` (`FloatunsidfMath.lean`).
2. `unsidfImpl_eq`: `unsidfImpl x = ofNat32 (x.setWidth 32)` for every `x`.

No vacuity: `floatunsidf_not_wrong_post` refutes the post with the result plus one;
`floatunsidf_faults` runs the input `1` (every step shifts) in the kernel with 24 CUs: it
runs out, so `floatunsidf_not_cu24` refutes the bound 24.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

theorem floatunsidfSpec_feasible : floatunsidfSpec.Feasible Generated.program floatunsidfEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `floatunsidfSpec` with the post `r0 = unsidfImpl r1`: the bytecode is the transcription. -/
def floatunsidfImplSpec : Spec :=
  { floatunsidfSpec with post := fun s s' => s'.regs 0 = unsidfImpl (s.regs 1) }

/-- The cut points at the joins after each step; the invariant: the rest of the binary
search, on `r1` (the value) and `r2` (the exponent), gives the result. The variant: the
longest remaining path (3 per step, 10 for the last step and the packing). -/
def unsidfAnnot (e : Nat) : Annot Generated.program where
  cuts := [e + 6, e + 9, e + 12, e + 15]
  inv j :=
    if j = e + 6 then some fun s0 s => u32S8 true (s.regs 1) (s.regs 2) = unsidfImpl (s0.regs 1)
    else if j = e + 9 then some fun s0 s => u32S4 true (s.regs 1) (s.regs 2) = unsidfImpl (s0.regs 1)
    else if j = e + 12 then some fun s0 s => u32S2 true (s.regs 1) (s.regs 2) = unsidfImpl (s0.regs 1)
    else if j = e + 15 then some fun s0 s => u32S1 true (s.regs 1) (s.regs 2) = unsidfImpl (s0.regs 1)
    else none
  variant j :=
    if j = e + 6 then some fun _ _ => 19 else if j = e + 9 then some fun _ _ => 16
    else if j = e + 12 then some fun _ _ => 13 else if j = e + 15 then some fun _ _ => 10
    else none

/-- Layer 1: the bytecode computes `unsidfImpl` within 25 CUs. -/
theorem floatunsidf_impl : Satisfies Generated.program floatunsidfEntry floatunsidfImplSpec := by
  vcgen_unfold (a := unsidfAnnot floatunsidfEntry)
    [floatunsidfImplSpec, floatunsidfSpec, floatunsidfEntry, unsidfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [unsidfImpl, u32Bits_hi, u32Bits_lo, u32S8_hi, u32S8_lo, u32S4_hi, u32S4_lo,
    u32S2_hi, u32S2_lo, u32S1_hi, u32S1_zero, u32S1_lo]

/-- The semantics of `__floatunsidf`, the same for every build. -/
def floatunsidfSem : SemSpec := floatunsidfSpec.sem

theorem floatunsidf_verified :
    Verified Generated.program floatunsidfEntry (floatunsidfSem.withBound floatunsidfSpec.cuBound) :=
  show Verified Generated.program floatunsidfEntry floatunsidfSpec from {
  sat := floatunsidf_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatunsidfImplSpec, floatunsidfSpec] at h ⊢; rw [h, unsidfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floatunsidfSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatunsidf` must meet `floatunsidfSem`: this one does. -/
theorem floatunsidf_correct : Correct Generated.program floatunsidfEntry floatunsidfSem :=
  floatunsidf_verified.correct

/-! ## No vacuity -/

/-- A concrete call: the input `1` (result `1.0`), 25 CUs. -/
def floatunsidfWitness : State := argState floatunsidfEntry 25 1#64 0 0 0

def floatunsidfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = ofNat32 ((s.regs 1).setWidth 32) + 1

theorem floatunsidf_not_wrong_post :
    ¬ Correct Generated.program floatunsidfEntry
      { floatunsidfSem with post := floatunsidfPostPlusOne } :=
  have hp : floatunsidfSpec.pre floatunsidfWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := floatunsidfSpec) floatunsidf_verified.sat floatunsidf_verified.cuIndep
    floatunsidfWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatunsidfSpec, floatunsidfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 24 CUs the input `1` (every step shifts) runs out before it returns. -/
theorem floatunsidf_faults :
    (runRet Generated.program 300 (argState floatunsidfEntry 24 1#64 0 0 0)).isFault = true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

theorem floatunsidf_not_cu24 :
    ¬ Satisfies Generated.program floatunsidfEntry { floatunsidfSpec with cuBound := fun _ => 24 } :=
  Satisfies.refute_fault (argState floatunsidfEntry 24 1#64 0 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) floatunsidf_faults

end Builtins.Float
