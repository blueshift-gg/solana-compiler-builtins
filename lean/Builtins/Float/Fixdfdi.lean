import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FixdfdiMath
import Builtins.NoVacuity
import Builtins.Float.Fixdfdi.Spec
import Builtins.Correct

/-!
# `__fixdfdi`: f64 to i64 (proved)

ABI: `a`'s bit pattern in `r1`, the `i64` result in `r0` (all 64 bits).

Contract: `r0` is Rust's saturating `a as i64` (`Binary64.toInt64Sat`): truncation toward
zero, NaN to 0, `|a| ≥ 2^63` (and `±∞`) to `i64::MAX` / `i64::MIN` by the sign. Rust's own
`as i64` guards the call (`__gedf2` against `-2^63`, `__gtdf2` against `2^63 - 1024`,
`__unorddf2`, in `libcall-probe`) and discards the result outside the range, but
`to_int_unchecked` and direct callers do not; like `__fixunsdfdi`, the spec pins the
saturating value on every input (the libgcc contract leaves it undefined).

The bytecode (`e = fixdfdiEntry`, loop-free, 4 paths), with `a = x << 1` (the sign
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
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

theorem fixdfdiSpec_feasible : fixdfdiSpec.Feasible Generated.program fixdfdiEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `fixdfdiSpec` with the post `r0 = fixdiImpl r1`: the bytecode is the transcription. -/
def fixdfdiImplSpec : Spec :=
  { fixdfdiSpec with post := fun s s' => s'.regs 0 = fixdiImpl (s.regs 1) }

/-- Layer 1: the bytecode computes `fixdiImpl` within 19 CUs. -/
theorem fixdfdi_impl : Satisfies Generated.program fixdfdiEntry fixdfdiImplSpec := by
  vcgen_tac [fixdfdiImplSpec, fixdfdiSpec, fixdfdiEntry, fixdiImpl]

/-- The semantics of `__fixdfdi`, the same for every build. -/
def fixdfdiSem : SemSpec := fixdfdiSpec.sem

theorem fixdfdi_verified :
    Verified Generated.program fixdfdiEntry (fixdfdiSem.withBound fixdfdiSpec.cuBound) :=
  show Verified Generated.program fixdfdiEntry fixdfdiSpec from {
  sat := fixdfdi_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixdfdiImplSpec, fixdfdiSpec] at h ⊢; rw [h, fixdiImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fixdfdiSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixdfdi` must meet `fixdfdiSem`: this one does. -/
theorem fixdfdi_correct : Correct Generated.program fixdfdiEntry fixdfdiSem :=
  fixdfdi_verified.correct

/-! ## No vacuity -/

/-- A concrete call: `-1.0` (`0xbff0000000000000`, result `-1`). -/
def fixdfdiWitness : State := argState fixdfdiEntry 19 0xbff0000000000000#64 0 0 0

def fixdfdiPostPlusOne (s s' : State) : Prop := s'.regs 0 = toInt64Sat (s.regs 1) + 1

theorem fixdfdi_not_wrong_post :
    ¬ Correct Generated.program fixdfdiEntry { fixdfdiSem with post := fixdfdiPostPlusOne } :=
  have hp : fixdfdiSpec.pre fixdfdiWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := fixdfdiSpec) fixdfdi_verified.sat fixdfdi_verified.cuIndep
    fixdfdiWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [fixdfdiSpec, fixdfdiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

/-- With 18 CUs, `-1.0` (the conversion path) runs out before it returns. -/
theorem fixdfdi_faults :
    (runRet Generated.program 300 (argState fixdfdiEntry 18 0xbff0000000000000#64 0 0 0)).isFault =
      true := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

theorem fixdfdi_not_cu18 :
    ¬ Satisfies Generated.program fixdfdiEntry { fixdfdiSpec with cuBound := fun _ => 18 } :=
  Satisfies.refute_fault (argState fixdfdiEntry 18 0xbff0000000000000#64 0 0 0)
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) fixdfdi_faults

end Builtins.Float
