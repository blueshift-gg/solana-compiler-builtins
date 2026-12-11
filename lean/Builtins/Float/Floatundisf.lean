import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.F32Conv
import Builtins.NoVacuity
import Builtins.Float.Floatundisf.Spec
import Builtins.Correct

/-!
# `__floatundisf`: u64 to f32 (proved)

ABI: the u64 in `r1`, the f32 result comes back zero-extended in `r0`.

The bytecode (`e = floatundisfEntry`, `src/float/f32conv.rs`'s `u64_bits` inlined):

```
      if r1 > 0x7fffffff goto HI
      (below 2^31: `u32_bits` on r1, r2 = 157 << 23: the steps by 16 (e + 1), 8 (e + 5),
       4 (e + 8), 2 (e + 11), 1 with the zero test (e + 14), then the tail at bit 31)
      r1 += r2 ; r0 = r1              ; (e + 25, shared with the upper path)
EXIT: exit
HI:   if r1 s> -1 goto UP
      (from 2^63: halve, keeping the dropped bit, round off 39 bits, add 189 << 23) ; goto EXIT
UP:   r2 = 188 << 23
      (the steps by 16 (e + 43), 8 (e + 49), 4 (e + 54), 2 (e + 59), 1 (e + 64), thresholds
       2^47, 2^55, 2^59, 2^61, 2^62 in registers, then the tail at bit 62)
      goto e + 25
```

Contract: `r0` is the binary32 rounding (nearest, ties to even) of the u64 `r1`
(`Binary32.ofNat64`), zero-extended.

Proof, in two layers:

1. `floatundisf_impl` (`vcgen_sound_split` with cut points at the joins of both binary
   searches, `e + 5`, `+ 8`, `+ 11`, `+ 14` and `e + 49`, `+ 54`, `+ 59`, `+ 64`): the
   bytecode computes `undisfImpl`.
2. `undisfImpl_eq`: `undisfImpl x = ofNat64 x`, zero-extended: below `2^31` by
   `n32Bits_val`, from `2^63` by `n64Half_val`, in between by `n64Bits_val`
   (`Float/F32Conv.lean`).

No vacuity: `floatundisf_not_wrong_post` refutes the post with the result plus one;
`floatundisf_faults` runs the input `2^31` (every step of the upper search shifts) in the
kernel with 33 CUs: it runs out, so `floatundisf_not_cu33` refutes the bound 33.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `floatundisfSpec` is not vacuous: a real call entry meets its `pre` and bound. -/
theorem floatundisfSpec_feasible : floatundisfSpec.Feasible Generated.program floatundisfEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- The bytecode of `__floatundisf`: the range tests, then each search's first step (its
exponent fields folded into constants) and `n32S8` / `n64S8`, or the halving. -/
def undisfImpl (x : BitVec 64) : BitVec 64 :=
  if 0x7fffffff#64 < x then
    if (-1#64).slt x then
      if 0x7fffffffffff#64 < x then n64S8 x 1577058304#64
      else n64S8 (x <<< 16) 1442840576#64
    else n64Half x 1585446912#64
  else
    if 0xffff#64 < x then n32S8 true x 1317011456#64
    else n32S8 true (x <<< 16) 1182793728#64

/-- `floatundisfSpec` with the post `r0 = undisfImpl r1`: the bytecode is the transcription. -/
def floatundisfImplSpec : Spec :=
  { floatundisfSpec with post := fun s s' => s'.regs 0 = undisfImpl (s.regs 1) }

/-- The cut points at the joins after each step of both searches; the invariant: the rest
of the search, on `r1` (the value) and `r2` (the exponent field), gives the result. The
variant: the longest remaining path. -/
def undisfAnnot (e : Nat) : Annot Generated.program where
  cuts := [e + 5, e + 8, e + 11, e + 14, e + 49, e + 54, e + 59, e + 64, e + 78]
  inv j :=
    if j = e + 5 then some fun s0 s => n32S8 true (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 8 then some fun s0 s => n32S4 true (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 11 then some fun s0 s => n32S2 true (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 14 then some fun s0 s => n32S1 true (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 49 then some fun s0 s => n64S8 (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 54 then some fun s0 s => n64S4 (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 59 then some fun s0 s => n64S2 (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 64 then some fun s0 s => n64S1 (s.regs 1) (s.regs 2) = undisfImpl (s0.regs 1)
    else if j = e + 78 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 5 then some fun _ _ => 23 else if j = e + 8 then some fun _ _ => 20
    else if j = e + 11 then some fun _ _ => 17 else if j = e + 14 then some fun _ _ => 14
    else if j = e + 49 then some fun _ _ => 27 else if j = e + 54 then some fun _ _ => 23
    else if j = e + 59 then some fun _ _ => 19 else if j = e + 64 then some fun _ _ => 15
    else if j = e + 78 then some fun _ _ => 0
    else none

/-- What closes a cut obligation once its paths are executed: the stage lemmas, then
`bv_omega` for the contradictory branch conditions. -/
macro "undisf_close" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [n32S8_hi, n32S8_lo, n32S4_hi, n32S4_lo, n32S2_hi, n32S2_lo, n32S1_hi,
    n32S1_zero, n32S1_lo, n64S8_hi, n64S8_lo, n64S4_hi, n64S4_lo, n64S2_hi, n64S2_lo, n64S1_hi,
    n64S1_lo]
  all_goals bv_omega))

-- One obligation per theorem (`Sbpf.VcSplit`), one at a time, to bound the memory.
set_option Elab.async false

theorem undisf_vc_entry :
    EntryVC Generated.program floatundisfEntry floatundisfImplSpec (undisfAnnot floatundisfEntry) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp only [undisfImpl, n64Half]
  all_goals (repeat' split)
  all_goals first | (with_reducible rfl) | (simp_all; done) | bv_omega

theorem undisf_vc_5 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 5) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

theorem undisf_vc_8 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 8) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

theorem undisf_vc_11 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 11) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

theorem undisf_vc_14 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 14) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

theorem undisf_vc_49 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 49) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

theorem undisf_vc_54 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 54) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

theorem undisf_vc_59 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 59) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

theorem undisf_vc_64 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 64) := by
  vc_run [floatundisfImplSpec, floatundisfSpec, floatundisfEntry, undisfAnnot]
  undisf_close

/-- The cut point after the function, past its last `goto` (`e + 77`): its invariant
is `False`, so that the symbolic run of the `goto`'s dead fall-through stops there instead
of executing the next function. -/
theorem undisf_vc_78 : CutVC Generated.program floatundisfEntry floatundisfImplSpec
    (undisfAnnot floatundisfEntry) (floatundisfEntry + 78) := by
  intro s0 _ _ s hinv
  simp [Annot.invAt, undisfAnnot, floatundisfEntry] at hinv

/-- Layer 1: the bytecode computes `undisfImpl` within 34 CUs. -/
theorem floatundisf_impl : Satisfies Generated.program floatundisfEntry floatundisfImplSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, undisfAnnot]; decide) @undisf_vc_entry
    ⟨@undisf_vc_5, @undisf_vc_8, @undisf_vc_11, @undisf_vc_14, @undisf_vc_49, @undisf_vc_54,
      @undisf_vc_59, @undisf_vc_64, @undisf_vc_78⟩

/-! ## Layer 2 -/

/-- `(-1).slt x` is `x < 2^63`. -/
theorem neg_one_slt (x : BitVec 64) : (-1#64).slt x = decide (x.toNat < 2 ^ 63) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond x]
  simp only [show (-1#64).toInt = -1 from rfl]
  apply decide_eq_decide.2
  split <;> omega

/-- The unsigned conversion, from the bytecode's branches: below `2^31` the lower search,
from `2^63` the halving, in between the upper search, each the model's rounding of `x`
under the sign `s` (`e` the exponent fields under that sign). -/
theorem u64Bits_val (z s : Bool) (x : BitVec 64) (e32 e64 eh : BitVec 64)
    (h32 : e32.toNat = Binary32.signBit s + 157 * 2 ^ 23)
    (h64 : e64.toNat = Binary32.signBit s + 188 * 2 ^ 23)
    (hh : eh.toNat = Binary32.signBit s + 189 * 2 ^ 23) (h0 : x.toNat ≠ 0) :
    (if 0x7fffffff#64 < x then
      if (-1#64).slt x then n64Bits x e64 else n64Half x eh
    else n32Bits z x e32) = (Binary32.roundExact s x.toNat 0).setWidth 64 := by
  have hx := x.isLt
  by_cases h1 : 0x7fffffff#64 < x
  · have h1' : 0x7fffffff < x.toNat := h1
    rw [ite_eq_left h1, neg_one_slt]
    by_cases h2 : x.toNat < 2 ^ 63
    · rw [ite_eq_left (by simp [h2]), n64Bits_val s x e64 h64 (by omega) h2]
    · rw [ite_eq_right (by simp [h2]), n64Half_val s x eh hh (by omega)]
  · have h1' : ¬ 0x7fffffff < x.toNat := h1
    rw [ite_eq_right h1, n32Bits_val z s x e32 h32 h0 (by omega)]

/-- Layer 2: the transcription is the model. -/
theorem undisfImpl_eq (x : BitVec 64) :
    undisfImpl x = (Binary32.ofNat64 x).setWidth 64 := by
  unfold Binary32.ofNat64
  by_cases h0 : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq h0
    subst this
    decide
  have h : undisfImpl x = (if 0x7fffffff#64 < x then
      if (-1#64).slt x then n64Bits x 1577058304#64 else n64Half x 1585446912#64
    else n32Bits true x 1317011456#64) := by
    unfold undisfImpl n64Bits n32Bits; rfl
  rw [h, u64Bits_val true false x 1317011456#64 1577058304#64 1585446912#64 rfl rfl rfl h0]

/-- The semantics of `__floatundisf`, the same for every build. -/
def floatundisfSem : SemSpec := floatundisfSpec.sem

theorem floatundisf_verified :
    Verified Generated.program floatundisfEntry (floatundisfSem.withBound floatundisfSpec.cuBound) :=
  show Verified Generated.program floatundisfEntry floatundisfSpec from {
  sat := floatundisf_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatundisfImplSpec, floatundisfSpec] at h ⊢; rw [h, undisfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := floatundisfSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatundisf` must meet `floatundisfSem`: this one does. -/
theorem floatundisf_correct : Correct Generated.program floatundisfEntry floatundisfSem :=
  floatundisf_verified.correct

/-! ## No vacuity -/

/-- A concrete call: the input `2^31` (result `0x4f000000`), 34 CUs. -/
def floatundisfWitness : State := argState floatundisfEntry 34 0x80000000#64 0 0 0

def floatundisfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.ofNat64 (s.regs 1)).setWidth 64 + 1

theorem floatundisf_not_wrong_post :
    ¬ Correct Generated.program floatundisfEntry
      { floatundisfSem with post := floatundisfPostPlusOne } :=
  have hp : floatundisfSpec.pre floatundisfWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := floatundisfSpec) floatundisf_verified.sat floatundisf_verified.cuIndep
    floatundisfWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatundisfSpec, floatundisfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 33 CUs the input `2^31` (every step of the upper search shifts) runs out before
it returns. -/
theorem floatundisf_faults :
    (runRet Generated.program 300 (argState floatundisfEntry 33 0x80000000#64 0 0 0)).isFault =
      true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

theorem floatundisf_not_cu33 :
    ¬ Satisfies Generated.program floatundisfEntry { floatundisfSpec with cuBound := fun _ => 33 } :=
  Satisfies.refute_fault (argState floatundisfEntry 33 0x80000000#64 0 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) floatundisf_faults

end Builtins.Float
