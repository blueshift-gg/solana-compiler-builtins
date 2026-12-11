import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Entry
import Builtins.Float.FixunssfdiMath
import Builtins.NoVacuity
import Builtins.Float.Fixunssfdi.Spec
import Builtins.Correct

/-!
# `__fixunssfdi`: f32 to u64 (proved)

ABI: the f32 is the low half of `r1` (codegen's callers zero-extend it, a softened `float`
argument being `zeroext`; the spec reads only the low half), the u64 result comes back in
`r0`.

The bytecode, slots `e .. e + 23` of `Builtins.Generated.program`
(`e = fixunssfdiEntry`; every `lddw` takes two slots), with unsigned comparisons:

```
      r0 = r1 ; r0 <<= 32             ; k: the f32 bits on top, the high half gone
      r2 = 0xc080000000000000 ll
      r1 = r0 ; r1 += r2              ; d = k - 1.0·2^32 (wrapping)
      r2 = 0x2000000000000000 ll
      if r2 > r1 goto CONV            ; 1.0 ≤ x < 2^64
      r0 = -1
      r2 = 0x4000000000000001 ll
      if r2 > r1 goto EXIT            ; 2^64 ≤ x ≤ +∞                  -> u64::MAX
      r0 = 0 ; goto EXIT              ; below 1.0, NaN, negatives       -> 0
CONV: r0 >>= 32 ; r0 <<= 40
      r2 = 0x8000000000000000 ll
      r0 |= r2                        ; m · 2^40, m = 2^23 + fraction
      r1 >>= 55 ; r1 ^= 63            ; 63 - (E - 127) = 190 - E
      r0 >>= r1
EXIT: exit
```

Contract: `r0` is Rust's saturating `x as u64` of the low half (`Binary32.toNat64Sat`):
truncation toward zero, NaN and negative values to 0, values `≥ 2^64` and `+∞` to
`u64::MAX`. Rust's `as` guards the call with `__gesf2` and `__gtsf2` (`libcall-probe`'s
`f32_::to_u64`) and discards the result out of range; the spec pins it anyway, as
`__fixunsdfdi`'s does.

The function is a leaf: no `call`/`callx` and no load or store.

Proof, in two layers:

1. `fixunssfdi_impl`: the bytecode computes `fixu32Impl` (`Float/FixunssfdiMath.lean`)
   (`vcgen_tac`).
2. `fixu32Impl_eq` (same file): `fixu32Impl x = toNat64Sat (f32Arg x)` for every `x`.

No vacuity: `fixunssfdi_not_wrong_post` refutes the post with the result plus one;
`fixunssfdi_cu_conv` shows that an input on the conversion path takes exactly 15 CUs, so
`fixunssfdi_not_cu14` refutes the bound 14 with the input `1.0`.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- `fixunssfdiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixunssfdiSpec_feasible : fixunssfdiSpec.Feasible Generated.program fixunssfdiEntry :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (by decide)

/-- `fixunssfdiSpec` with the post `r0 = fixu32Impl r1`: the bytecode is the transcription. -/
def fixunssfdiImplSpec : Spec :=
  { fixunssfdiSpec with post := fun s s' => s'.regs 0 = fixu32Impl (s.regs 1) }

/-- Layer 1: the bytecode computes `fixu32Impl` within 15 CUs. -/
theorem fixunssfdi_impl : Satisfies Generated.program fixunssfdiEntry fixunssfdiImplSpec := by
  vcgen_tac [fixunssfdiImplSpec, fixunssfdiSpec, fixunssfdiEntry, fixu32Impl]

/-- The semantics of `__fixunssfdi`, the same for every build: `fixunssfdiSpec` without its
bound (`Builtins/Correct.lean`). -/
def fixunssfdiSem : SemSpec := fixunssfdiSpec.sem

/-- `__fixunssfdi` meets `fixunssfdiSpec`: `fixunssfdi_impl` and `fixu32Impl_eq`. -/
theorem fixunssfdi_verified :
    Verified Generated.program fixunssfdiEntry (fixunssfdiSem.withBound fixunssfdiSpec.cuBound) :=
  show Verified Generated.program fixunssfdiEntry fixunssfdiSpec from {
  sat := fixunssfdi_impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixunssfdiImplSpec, fixunssfdiSpec] at h ⊢; rw [h, fixu32Impl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fixunssfdiSpec_feasible
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixunssfdi` must meet `fixunssfdiSem`: this one does (within the
harness bound). -/
theorem fixunssfdi_correct : Correct Generated.program fixunssfdiEntry fixunssfdiSem :=
  fixunssfdi_verified.correct

/-! ## No vacuity -/

/-- An input on the conversion path (`d < 2^61`) takes exactly 15 CUs. -/
def fixunssfdiCuSpec : Spec :=
  { fixunssfdiSpec with
    pre := fun s => 15 ≤ s.cu ∧ s.regs 1 <<< 32 + 0xc080000000000000#64 < 0x2000000000000000#64
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fixunssfdi_cu_conv : Satisfies Generated.program fixunssfdiEntry fixunssfdiCuSpec := by
  vcgen_tac [fixunssfdiCuSpec, fixunssfdiSpec, fixunssfdiEntry]

/-- A concrete call: the operand `1.0` (`0x3f800000`), 15 CUs. -/
def fixunssfdiWitness : State := argState fixunssfdiEntry 15 0x3f800000#64 0 0 0

/-- The conversion plus one. -/
def fixunssfdiPostPlusOne (s s' : State) : Prop :=
  s'.regs 0 = Binary32.toNat64Sat (f32Arg (s.regs 1)) + 1

theorem fixunssfdi_not_wrong_post :
    ¬ Correct Generated.program fixunssfdiEntry
      { fixunssfdiSem with post := fixunssfdiPostPlusOne } :=
  have hp : fixunssfdiSpec.pre fixunssfdiWitness :=
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := fixunssfdiSpec) fixunssfdi_verified.sat fixunssfdi_verified.cuIndep
    fixunssfdiWitness (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [fixunssfdiSpec, fixunssfdiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem fixunssfdi_not_cu14 :
    ¬ Satisfies Generated.program fixunssfdiEntry { fixunssfdiSpec with cuBound := fun _ => 14 } :=
  fixunssfdi_cu_conv.refute_cu fixunssfdiWitness
    (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
