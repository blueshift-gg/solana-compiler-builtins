import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FixsfdiMath
import Builtins.NoVacuity
import Builtins.Float.Fixsfdi.Spec
import Builtins.Correct

/-!
# `__fixsfdi`: f32 to i64 (proved)

ABI: the f32 is the low half of `r1` (the spec reads only the low half), the i64 result
comes back in `r0`.

The bytecode, slots `e .. e + 32` of `Builtins.Generated.program` (`e = fixsfdiEntry`;
every `lddw` takes two slots), with unsigned comparisons of `d`:

```
      r2 = r1 ; r2 <<= 33             ; |x|'s bits on top (sign and high half gone)
      r3 = 0x8100000000000000 ll
      r2 += r3                        ; d = |x| - 1.0 (as bits·2^33, wrapping)
      r1 <<= 32                       ; k: the f32 bits on top, sign on bit 63
      r3 = 0x3f00000000000000 ll
      if r3 > r2 goto CONV            ; 1 ≤ |x| < 2^63
      r0 = 0
      r3 = 0x8000000000000001 ll
      if r3 > r2 goto SAT             ; 2^63 ≤ |x| ≤ ∞
      goto EXIT                       ; |x| < 1, NaN                     -> 0
SAT:  r1 s>>= 63
      r2 = 0x7fffffffffffffff ll
      r1 ^= r2 ; r0 = r1              ; i64::MAX, or i64::MIN if negative
      goto EXIT
CONV: r0 = r1 ; r0 >>= 32 ; r0 <<= 40
      r3 = 0x8000000000000000 ll
      r0 |= r3                        ; m · 2^40, m = 2^23 + fraction
      r2 >>= 56 ; r2 ^= 63            ; 63 - (E - 127) = 190 - E
      r0 >>= r2
      r1 s>>= 63                      ; s: all ones if negative, else 0
      r0 ^= r1 ; r0 -= r1             ; (r ^ s) - s: -r if negative
EXIT: exit
```

Contract: `r0` is Rust's saturating `x as i64` of the low half (`Binary32.toInt64Sat`):
truncation toward zero, NaN to 0, magnitudes `≥ 2^63` and `±∞` to `i64::MAX` or
`i64::MIN` by the sign. Rust's `as` guards the call with `__gesf2`, `__gtsf2` and
`__unordsf2` (`libcall-probe`'s `f32_::to_i64`) and discards the result out of range; the
spec pins it anyway.

The function is a leaf: no `call`/`callx` and no load or store.

Proof, in two layers:

1. `fixsfdi_impl`: the bytecode computes `fixs32Impl` (`Float/FixsfdiMath.lean`)
   (`vcgen_tac`).
2. `fixs32Impl_eq` (same file): `fixs32Impl x = toInt64Sat (f32Arg x)` for every `x`.

No vacuity: `fixsfdi_not_wrong_post` refutes the post with the result plus one;
`fixsfdi_cu_conv` shows that an input on the conversion path takes exactly 19 CUs, so
`fixsfdi_not_cu18` refutes the bound 18 with the input `1.0`.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `fixsfdiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixsfdiSpec_feasible : fixsfdiSpec.Feasible Generated.program fixsfdiEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `fixsfdiSpec` with the post `r0 = fixs32Impl r1`: the bytecode is the transcription. -/
def fixsfdiImplSpec : Spec :=
  { fixsfdiSpec with post := fun s s' => s'.regs 0 = fixs32Impl (s.regs 1) }

/-- Layer 1: the bytecode computes `fixs32Impl` within 19 CUs. -/
theorem fixsfdi_impl : Satisfies Generated.program fixsfdiEntry fixsfdiImplSpec := by
  vcgen_tac [fixsfdiImplSpec, fixsfdiSpec, fixsfdiEntry, fixs32Impl]

/-- The semantics of `__fixsfdi`, the same for every build: `fixsfdiSpec` without its
bound (`Builtins/Correct.lean`). -/
def fixsfdiSem : SemSpec := fixsfdiSpec.sem

/-- `__fixsfdi` meets `fixsfdiSpec`: `fixsfdi_impl` and `fixs32Impl_eq`. -/
theorem fixsfdi_verified :
    Verified Generated.program fixsfdiEntry (fixsfdiSem.withBound fixsfdiSpec.cuBound) :=
  show Verified Generated.program fixsfdiEntry fixsfdiSpec from {
  sat := fixsfdi_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixsfdiImplSpec, fixsfdiSpec] at h ⊢; rw [h, fixs32Impl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fixsfdiSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixsfdi` must meet `fixsfdiSem`: this one does (within the harness
bound). -/
theorem fixsfdi_correct : Correct Generated.program fixsfdiEntry fixsfdiSem :=
  fixsfdi_verified.correct

/-! ## No vacuity -/

/-- An input on the conversion path (`d < 0x3f00…`) takes exactly 19 CUs. -/
def fixsfdiCuSpec : Spec :=
  { fixsfdiSpec with
    pre := fun s => 19 ≤ s.cu ∧ s.regs 1 <<< 33 + 0x8100000000000000#64 < 0x3f00000000000000#64
    post := fun s s' => s'.cu + 19 = s.cu }

theorem fixsfdi_cu_conv : Satisfies Generated.program fixsfdiEntry fixsfdiCuSpec := by
  vcgen_tac [fixsfdiCuSpec, fixsfdiSpec, fixsfdiEntry]

/-- A concrete call: the operand `1.0` (`0x3f800000`), 19 CUs. -/
def fixsfdiWitness : State := argState fixsfdiEntry 19 0x3f800000#64 0 0 0

/-- The conversion plus one. -/
def fixsfdiPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = Binary32.toInt64Sat (f32Arg (s.regs 1)) + 1

theorem fixsfdi_not_wrong_post :
    ¬ Correct Generated.program fixsfdiEntry { fixsfdiSem with post := fixsfdiPostPlusOne } :=
  have hp : fixsfdiSpec.pre fixsfdiWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := fixsfdiSpec) fixsfdi_verified.sat fixsfdi_verified.cuIndep
    fixsfdiWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [fixsfdiSpec, fixsfdiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem fixsfdi_not_cu18 :
    ¬ Satisfies Generated.program fixsfdiEntry { fixsfdiSpec with cuBound := fun _ => 18 } :=
  fixsfdi_cu_conv.refute_cu fixsfdiWitness
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
