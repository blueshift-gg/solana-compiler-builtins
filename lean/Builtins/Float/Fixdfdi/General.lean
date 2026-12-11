import Sbpf.VcgenTac
import Builtins.Float.Entry
import Builtins.Float.FixdfdiMath
import Builtins.Witness
import Builtins.Generated.Code.Fixdfdi
import Builtins.Contains
import Builtins.Float.Fixdfdi.Spec
import Builtins.Correct

/-!
# `__fixdfdi`: f64 to i64 (proved, for any program that holds its code)

ABI: `a`'s bit pattern in `r1`, the `i64` result in `r0` (all 64 bits).

Contract: `r0` is Rust's saturating `a as i64` (`Binary64.toInt64Sat`): truncation toward
zero, NaN to 0, `|a| ≥ 2^63` (and `±∞`) to `i64::MAX` / `i64::MIN` by the sign. Rust's own
`as i64` guards the call (`__gedf2` against `-2^63`, `__gtdf2` against `2^63 - 1024`,
`__unorddf2`, in `libcall-probe`) and discards the result outside the range, but
`to_int_unchecked` and direct callers do not; like `__fixunsdfdi`, the spec pins the
saturating value on every input (the libgcc contract leaves it undefined).

The bytecode (`e` the slot from which a program holds `Builtins.Generated.Code.fixdfdi`, loop-free, 4 paths), with `a = x << 1` (the sign
shifted out) compared unsigned against `1.0`, `2^63` and `+∞ + 1`, each doubled:

```
      r0 = 0 ; r2 = r1 ; r2 <<= 1
      if 0x7fe0000000000000 > r2 goto EXIT          ; |x| < 1          -> 0
      if 0x87c0000000000000 > r2 goto CONV          ; 1 ≤ |x| < 2^63
      if 0xffe0000000000001 > r2 goto SAT           ; 2^63 ≤ |x| ≤ ∞
      goto EXIT                                     ; NaN              -> 0
SAT:  r1 >>= 63 ; r1 += i64::MAX ; r0 = r1 ; goto EXIT
CONV: r2 >>= 53 ; r3 = 0x43e ; r3 -= r2             ; 1086 - E ∈ [1, 63]
      r0 = r1 ; r0 <<= 11 ; r0 |= 2^63 ; r0 >>= r3  ; |x| truncated
      r1 s>>= 63 ; r0 ^= r1 ; r0 -= r1              ; negated if x < 0
EXIT: exit
```

Proof, in two layers:

1. `fixdfdi_impl` (`vcgen_tac`): the bytecode computes `fixdiImpl`
   (`Float/FixdfdiMath.lean`).
2. `fixdiImpl_eq`: `fixdiImpl x = toInt64Sat x` for every bit pattern, through
   `__fixunsdfdi`'s transcription of `|x|` (`fixImpl_eq`): both sides are
   `toNat64Sat |x|` saturated at `2^63` and signed (`fixdiImpl_eq_abs`, `toInt64Sat_eq`).

No vacuity: `fixdfdi_not_wrong_post` refutes the post with the result plus one;
`fixdfdi_faults` runs `-1.0` (the conversion path, the longest: 19 CUs) in the kernel with
18 CUs, so `fixdfdi_not_cu18` refutes the bound 18.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fixdfdi`): the layer-1 proofs run on the code alone
(`Generated.Code.fixdfdi.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Fixdfdi.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__fixdfdi` is a leaf: it stays in its slots and calls nothing. -/
theorem fixdfdi_leaf : Generated.Code.fixdfdi.LeafOk := by leaf_ok

theorem fixdfdiSpec_feasible (p : Program) (e : Nat) : fixdfdiSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- `fixdfdiSpec` with the post `r0 = fixdiImpl r1`: the bytecode is the transcription. -/
def fixdfdiImplSpec : Spec :=
  { fixdfdiSpec with post := fun s s' => s'.regs 0 = fixdiImpl (s.regs 1) }

/-- Layer 1: the bytecode computes `fixdiImpl` within 19 CUs. -/
theorem fixdfdi_impl_local : Satisfies Generated.Code.fixdfdi.prog 0 fixdfdiImplSpec := by
  vcgen_tac [fixdfdiImplSpec, fixdfdiSpec, fixdiImpl]

/-- `fixdfdi_impl_local`, wherever a program holds the code. -/
theorem fixdfdi_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfdi) : Satisfies p e fixdfdiImplSpec :=
  fixdfdi_impl_local.at_leaf fixdfdi_leaf h (by pc_free)

/-- The semantics of `__fixdfdi`, the same for every build. -/
def fixdfdiSem : SemSpec := fixdfdiSpec.sem

theorem fixdfdi_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfdi) :
    Verified p e (fixdfdiSem.withBound fixdfdiSpec.cuBound) :=
  show Verified p e fixdfdiSpec from {
  sat := (fixdfdi_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixdfdiImplSpec, fixdfdiSpec] at h ⊢; rw [h, fixdiImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (fixdfdiSpec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixdfdi` must meet `fixdfdiSem`: this one does. -/
theorem fixdfdi_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfdi) : Correct p e fixdfdiSem :=
  (fixdfdi_verified_at p e h).correct

/-! ## No vacuity -/

/-- A concrete call at slot `e`: `-1.0` (`0xbff0000000000000`, result `-1`). -/
def fixdfdiWitnessAt (e : Nat) : State := argState e 19 0xbff0000000000000#64 0 0 0

def fixdfdiPostPlusOne (s s' : State) : Prop := s'.regs 0 = toInt64Sat (s.regs 1) + 1

theorem fixdfdi_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfdi) :
    ¬ Correct p e { fixdfdiSem with post := fixdfdiPostPlusOne } :=
  have hp : fixdfdiSpec.pre (fixdfdiWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fixdfdiSpec) (fixdfdi_verified_at p e h).sat (fixdfdi_verified_at p e h).cuIndep
    (fixdfdiWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [fixdfdiSpec, fixdfdiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 18 CUs, `-1.0` (the conversion path) runs out before it returns. -/
theorem fixdfdi_faults_local :
    (runRet Generated.Code.fixdfdi.prog 300 (argState 0 18 0xbff0000000000000#64 0 0 0)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- `fixdfdi_faults_local`, wherever a program holds the code. -/
theorem fixdfdi_faults_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfdi) :
    (runRet p 300 (argState e 18 0xbff0000000000000#64 0 0 0)).isFault =
      true :=
  runRet_at_leaf (s := argState 0 18 0xbff0000000000000#64 0 0 0) fixdfdi_leaf h rfl
    (argState_frames _ _ _ _ _ _) rfl fixdfdi_faults_local trivial

theorem fixdfdi_not_cu18_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfdi) :
    ¬ Satisfies p e { fixdfdiSpec with cuBound := fun _ => 18 } :=
  Satisfies.refute_fault (argState e 18 0xbff0000000000000#64 0 0 0)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (fixdfdi_faults_at p e h)

end Builtins.Float
