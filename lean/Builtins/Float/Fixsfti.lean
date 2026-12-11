import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FixsftiMath
import Builtins.NoVacuity
import Builtins.Float.Fixsfti.Spec
import Builtins.Correct

/-!
# `__fixsfti`: f32 to i128 (proved)

ABI (`libcall-probe`'s `f32_::to_i128`): the f32 is the low half of `r1` (the spec reads
only the low half), and the i128 comes back in two halves, the low one in `r0` and the
high one in `r2`, as `__divti3` returns its quotient.

The bytecode, slots `e .. e + 57` of `Builtins.Generated.program` (`e = fixsftiEntry`;
every `lddw` takes two slots), with unsigned comparisons of `d`:

```
      r0 = r1
      r1 <<= 33                       ; |x|'s bits on top (sign and high half gone)
      r2 = 0x8100000000000000 ll
      r1 += r2                        ; d = |x| - 1.0 (as bits·2^33, wrapping)
      r0 <<= 32
      r3 = r0 ; r3 s>>= 63            ; s: all ones if negative, else 0
      r0 >>= 32                       ; the low half
      r2 = 0x4000000000000000 ll
      if r2 > r1 goto ONE             ; 1 ≤ |x| < 2^64
      r2 = 0x7f00000000000000 ll
      if r2 > r1 goto TWO             ; 2^64 ≤ |x| < 2^127
      goto SAT
TWO:  r0 <<= 39
      r2 = 0x3fffff8000000000 ll
      r0 &= r2
      r2 = 0x4000000000000000 ll
      r0 |= r2                        ; m = (2^23 + f) · 2^39, implicit bit on bit 62
      r0 ^= r3 ; r0 -= r3             ; sm = (m ^ s) - s: ±m
      r1 >>= 56 ; r1 += -63           ; j = E - 190 ∈ [1, 63]
      r3 = r1 ; r3 ^= 63
      r2 = r0 ; r2 s>>= r3            ; hi = sm >> (63 - j) (arithmetic)
      r0 <<= 1 ; r0 <<= r1            ; lo = (sm << 1) << j
      goto EXIT
ONE:  r0 <<= 40
      r2 = 0x8000000000000000 ll
      r0 |= r2                        ; (2^23 + f) · 2^40
      r1 >>= 56 ; r1 ^= 63
      r0 >>= r1                       ; r = |x| truncated, as __fixsfdi
      r0 ^= r3 ; r0 -= r3             ; lo = (r ^ s) - s
      r2 = r3                         ; hi = s
EXIT: exit
SAT:  r2 = 0
      r4 = 0x8000000000000001 ll
      r0 = 0
      if r4 > r1 goto MAX             ; 2^127 ≤ |x| ≤ ∞
      goto EXIT                       ; |x| < 1, NaN                     -> 0
MAX:  r1 = 0x7fffffffffffffff ll
      r2 = r3 ; r2 ^= r1              ; hi = i64::MAX ^ s
      r3 ^= -1 ; r0 = r3              ; lo = !s: i128::MAX, or i128::MIN if negative
      goto EXIT
```

The function ends with a `goto`, so `fixsftiAnnot` puts a cut with invariant `False` at
`e + 58`, right after it: the symbolic run of its dead fall-through stops there, whatever
function the linker places next.

Contract: `r2:r0` is Rust's saturating `x as i128` of the low half
(`Binary32.toInt128Sat`): truncation toward zero, NaN to 0, magnitudes `≥ 2^127` and `±∞`
to `i128::MAX` or `i128::MIN` by the sign. Rust's `as i128` guards the call with
`__gesf2`, `__gtsf2` and `__unordsf2` and discards the result out of range; the spec pins
it anyway.

The function is a leaf: no `call`/`callx` and no load or store.

Proof, in two layers:

1. `fixsfti_impl`: the bytecode computes `fixsftiLo`/`fixsftiHi` (`Float/FixsftiMath.lean`)
   (`vcgen_unfold` with `fixsftiAnnot`).
2. `fixsfti_eq` (same file): `fixsftiHi x ++ fixsftiLo x = toInt128Sat (f32Arg x)` for every
   `x`; on the two-word path the negation is that of the significand (`toi128_shl_sext`).

No vacuity: `fixsfti_not_wrong_post` refutes the post with the result plus one;
`fixsfti_cu_two` shows that an input on the two-word path takes exactly 29 CUs, so
`fixsfti_not_cu28` refutes the bound 28 with the input `-2^64`.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `fixsftiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixsftiSpec_feasible : fixsftiSpec.Feasible Generated.program fixsftiEntry :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `fixsftiSpec` with the post `r0 = fixsftiLo r1 ∧ r2 = fixsftiHi r1`: the bytecode is
the transcription. -/
def fixsftiImplSpec : Spec :=
  { fixsftiSpec with
    post := fun s s' => s'.regs 0 = fixsftiLo (s.regs 1) ∧ s'.regs 2 = fixsftiHi (s.regs 1) }

/-- One cut, right after the final `goto` (`e + 58`), with invariant `False`. -/
def fixsftiAnnot (e : Nat) : Annot Generated.program where
  cuts := [e + 58]
  inv j := if j = e + 58 then some fun _ _ => False else none
  variant j := if j = e + 58 then some fun _ _ => 0 else none

/-- Layer 1: the bytecode computes the transcription within 29 CUs. -/
theorem fixsfti_impl : Satisfies Generated.program fixsftiEntry fixsftiImplSpec := by
  vcgen_unfold (a := fixsftiAnnot fixsftiEntry) [fixsftiImplSpec, fixsftiSpec, fixsftiEntry,
    fixsftiAnnot, fixsftiLo, fixsftiHi, fixsftiSm, fixsftiS, fixsftiD]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first | vcgen_solve | simp_all [← BitVec.not_lt]

/-- The semantics of `__fixsfti`, the same for every build: `fixsftiSpec` without its bound
(`Builtins/Correct.lean`). -/
def fixsftiSem : SemSpec := fixsftiSpec.sem

/-- `__fixsfti` meets `fixsftiSpec`: `fixsfti_impl` and `fixsfti_eq`. -/
theorem fixsfti_verified :
    Verified Generated.program fixsftiEntry (fixsftiSem.withBound fixsftiSpec.cuBound) :=
  show Verified Generated.program fixsftiEntry fixsftiSpec from {
  sat := fixsfti_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixsftiImplSpec, fixsftiSpec] at h ⊢
      rw [h.1, h.2, fixsfti_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fixsftiSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixsfti` must meet `fixsftiSem`: this one does (within the harness
bound). -/
theorem fixsfti_correct : Correct Generated.program fixsftiEntry fixsftiSem :=
  fixsfti_verified.correct

/-! ## No vacuity -/

/-- An input on the two-word path (`2^64 ≤ |x| < 2^127`) takes exactly 29 CUs. -/
def fixsftiCuSpec : Spec :=
  { fixsftiSpec with
    pre := fun s => 29 ≤ s.cu ∧ 0x4000000000000000#64 ≤ s.regs 1 <<< 33 + 0x8100000000000000#64 ∧
      s.regs 1 <<< 33 + 0x8100000000000000#64 < 0x7f00000000000000#64
    post := fun s s' => s'.cu + 29 = s.cu }

theorem fixsfti_cu_two : Satisfies Generated.program fixsftiEntry fixsftiCuSpec := by
  vcgen_unfold (a := fixsftiAnnot fixsftiEntry) [fixsftiCuSpec, fixsftiSpec, fixsftiEntry,
    fixsftiAnnot]
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals first | vcgen_solve | simp_all [← BitVec.not_lt]

/-- A concrete call: the operand `-2^64` (`0xdf800000`), 29 CUs. -/
def fixsftiWitness : State := argState fixsftiEntry 29 0xdf800000#64 0 0 0

/-- The conversion plus one. -/
def fixsftiPostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = Binary32.toInt128Sat (f32Arg (s.regs 1)) + 1

theorem fixsfti_not_wrong_post :
    ¬ Correct Generated.program fixsftiEntry { fixsftiSem with post := fixsftiPostPlusOne } :=
  have hp : fixsftiSpec.pre fixsftiWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := fixsftiSpec) fixsfti_verified.sat fixsfti_verified.cuIndep
    fixsftiWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [fixsftiSpec, fixsftiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem fixsfti_not_cu28 :
    ¬ Satisfies Generated.program fixsftiEntry { fixsftiSpec with cuBound := fun _ => 28 } :=
  fixsfti_cu_two.refute_cu fixsftiWitness
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide, by decide⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
