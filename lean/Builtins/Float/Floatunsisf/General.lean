import Sbpf.VcgenTac
import Builtins.Float.Entry
import Builtins.Float.F32Conv
import Builtins.Witness
import Builtins.Generated.Code.Floatunsisf
import Builtins.Contains
import Builtins.Float.Floatunsisf.Spec
import Builtins.Correct

/-!
# `__floatunsisf`: u32 to f32 (proved, for any program that holds its code)

ABI: the u32 is the low half of `r1` (codegen's callers zero-extend it; the spec reads
only the low half), the f32 result comes back zero-extended in `r0`.

The bytecode (`e` the slot from which a program holds `Builtins.Generated.Code.floatunsisf`, `src/float/f32conv.rs`'s `u32_bits` inlined):

```
      r2 = 157 << 23                  ; the exponent field of a leading bit at 31, minus one
      r1 <<= 32 ; r1 >>= 32           ; x = low half, zero-extended
      if r1 > 0xffff goto e+6
      r2 = 141 << 23 ; r1 <<= 16
e+6:  if r1 > 0xffffff goto e+9 ; r2 += -(8 << 23) ; r1 <<= 8
e+9:  if r1 > 0xfffffff goto e+12 ; r2 += -(4 << 23) ; r1 <<= 4
e+12: if r1 > 0x3fffffff goto e+15 ; r2 += -(2 << 23) ; r1 <<= 2
e+15: if r1 > 0x7fffffff goto TAIL
      r0 = 0 ; if r1 == 0 goto EXIT   ; only `x = 0` gets here with `x = 0`
      r2 += -(1 << 23) ; r1 <<= 1
TAIL: r3 = r1 ; r3 >>= 8 ; r3 &= 1    ; the kept lsb
      r1 += r3 ; r1 += 127 ; r1 >>= 8 ; r1 += r2 ; r0 = r1
EXIT: exit
```

A binary search normalizes `x` to `[2^31, 2^32)`, lowering the exponent field with each
shift; adding `127` and the kept lsb rounds the 8 dropped bits to nearest, ties to even,
and a carry out of the significand rolls into the exponent field.

Proof, in two layers:

1. `floatunsisf_impl` (`vcgen_tac` with cut points at the joins `e + 6`, `+ 9`, `+ 12`,
   `+ 15`, each invariant saying that the remaining stage of `n32Bits` on `r1`, `r2` is
   the result): the bytecode computes `unsisfImpl`.
2. `unsisfImpl_eq`: `unsisfImpl x = ofNat32 (low half of x)`, zero-extended, by
   `n32Bits_unsigned` (`Float/F32Conv.lean`): every stage computes the final normalized
   form (`finP 31`), whose value is the model's rounding (`roundExact32_int`).

No vacuity: `floatunsisf_not_wrong_post` refutes the post with the result plus one;
`floatunsisf_faults` runs the input `1` (every step shifts) in the kernel with 28 CUs: it
runs out, so `floatunsisf_not_cu28` refutes the bound 28.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.floatunsisf`): the layer-1 proofs run on the code alone
(`Generated.Code.floatunsisf.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Floatunsisf.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `__floatunsisf` is a leaf: it stays in its slots and calls nothing. -/
theorem floatunsisf_leaf : Generated.Code.floatunsisf.LeafOk := by leaf_ok

/-- `floatunsisfSpec` is not vacuous: a real call entry meets its `pre` and bound. -/
theorem floatunsisfSpec_feasible (p : Program) (e : Nat) : floatunsisfSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- The bytecode of `__floatunsisf`: the first step (its exponent fields folded into
constants), then `n32S8`. -/
def unsisfImpl (x : BitVec 64) : BitVec 64 :=
  if 0xffff#64 < x <<< 32 >>> 32 then n32S8 true (x <<< 32 >>> 32) 1317011456#64
  else n32S8 true (x <<< 32 >>> 32 <<< 16) 1182793728#64

/-- `floatunsisfSpec` with the post `r0 = unsisfImpl r1`: the bytecode is the transcription. -/
def floatunsisfImplSpec : Spec :=
  { floatunsisfSpec with post := fun s s' => s'.regs 0 = unsisfImpl (s.regs 1) }

/-- The cut points at the joins after each step; the invariant: the rest of the binary
search, on `r1` (the value) and `r2` (the exponent field), gives the result. The variant:
the longest remaining path. -/
def unsisfAnnot (e : Nat) : Annot Generated.Code.floatunsisf.prog where
  cuts := [e + 6, e + 9, e + 12, e + 15]
  inv j :=
    if j = e + 6 then some fun s0 s => n32S8 true (s.regs 1) (s.regs 2) = unsisfImpl (s0.regs 1)
    else if j = e + 9 then some fun s0 s => n32S4 true (s.regs 1) (s.regs 2) = unsisfImpl (s0.regs 1)
    else if j = e + 12 then some fun s0 s => n32S2 true (s.regs 1) (s.regs 2) = unsisfImpl (s0.regs 1)
    else if j = e + 15 then some fun s0 s => n32S1 true (s.regs 1) (s.regs 2) = unsisfImpl (s0.regs 1)
    else none
  variant j :=
    if j = e + 6 then some fun _ _ => 23 else if j = e + 9 then some fun _ _ => 20
    else if j = e + 12 then some fun _ _ => 17 else if j = e + 15 then some fun _ _ => 14
    else none

/-- Layer 1: the bytecode computes `unsisfImpl` within 29 CUs. -/
theorem floatunsisf_impl_local : Satisfies Generated.Code.floatunsisf.prog 0 floatunsisfImplSpec := by
  vcgen_unfold (a := unsisfAnnot 0)
    [floatunsisfImplSpec, floatunsisfSpec, unsisfAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [unsisfImpl, n32S8_hi, n32S8_lo, n32S4_hi, n32S4_lo,
    n32S2_hi, n32S2_lo, n32S1_hi, n32S1_zero, n32S1_lo]
  all_goals bv_omega

/-- `floatunsisf_impl_local`, wherever a program holds the code. -/
theorem floatunsisf_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatunsisf) : Satisfies p e floatunsisfImplSpec :=
  floatunsisf_impl_local.at_leaf floatunsisf_leaf h (by pc_free)

/-- Layer 2: the transcription is the model. -/
theorem unsisfImpl_eq (x : BitVec 64) :
    unsisfImpl x = (Binary32.ofNat32 (x.setWidth 32)).setWidth 64 := by
  have h1 : unsisfImpl x = n32Bits true (x <<< 32 >>> 32) 1317011456#64 := by
    unfold unsisfImpl n32Bits; rfl
  have hz := zext32_toNat' x
  have h2 : (x <<< 32 >>> 32).setWidth 32 = x.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, hz, Nat.mod_mod]
  rw [h1, n32Bits_unsigned _ (by rw [hz]; exact Nat.mod_lt _ (by decide)), h2]

/-- The semantics of `__floatunsisf`, the same for every build. -/
def floatunsisfSem : SemSpec := floatunsisfSpec.sem

theorem floatunsisf_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatunsisf) :
    Verified p e (floatunsisfSem.withBound floatunsisfSpec.cuBound) :=
  show Verified p e floatunsisfSpec from {
  sat := (floatunsisf_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [floatunsisfImplSpec, floatunsisfSpec] at h ⊢; rw [h, unsisfImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (floatunsisfSpec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__floatunsisf` must meet `floatunsisfSem`: this one does. -/
theorem floatunsisf_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatunsisf) : Correct p e floatunsisfSem :=
  (floatunsisf_verified_at p e h).correct

/-! ## No vacuity -/

/-- A concrete call at slot `e`: the input `1` (result `1.0`), 29 CUs. -/
def floatunsisfWitnessAt (e : Nat) : State := argState e 29 1#64 0 0 0

def floatunsisfPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = (Binary32.ofNat32 ((s.regs 1).setWidth 32)).setWidth 64 + 1

theorem floatunsisf_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatunsisf) :
    ¬ Correct p e
      { floatunsisfSem with post := floatunsisfPostPlusOne } :=
  have hp : floatunsisfSpec.pre (floatunsisfWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := floatunsisfSpec) (floatunsisf_verified_at p e h).sat (floatunsisf_verified_at p e h).cuIndep
    (floatunsisfWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [floatunsisfSpec, floatunsisfPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 28 CUs the input `1` (every step shifts) runs out before it returns. -/
theorem floatunsisf_faults_local :
    (runRet Generated.Code.floatunsisf.prog 300 (argState 0 28 1#64 0 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `floatunsisf_faults_local`, wherever a program holds the code. -/
theorem floatunsisf_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatunsisf) :
    (runRet p 300 (argState e 28 1#64 0 0 0)).isFault = true :=
  runRet_at_leaf (s := argState 0 28 1#64 0 0 0) floatunsisf_leaf h rfl
    (argState_frames _ _ _ _ _ _) rfl floatunsisf_faults_local trivial

theorem floatunsisf_not_cu28_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.floatunsisf) :
    ¬ Satisfies p e { floatunsisfSpec with cuBound := fun _ => 28 } :=
  Satisfies.refute_fault (argState e 28 1#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (floatunsisf_faults_at p e h)

end Builtins.Float
