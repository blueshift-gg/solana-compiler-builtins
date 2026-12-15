import Sbpf.VcgenTac
import Builtins.Float.Entry
import Builtins.Float.FixunssftiMath
import Builtins.Witness
import Builtins.Float.Fixunssfti.Spec
import Builtins.Correct
import Builtins.Generated.Code.Fixunssfti
import Builtins.Contains

/-!
# `__fixunssfti`: f32 to u128 (proved, for any program that holds its code)

ABI (`libcall-probe`'s `f32_::to_u128` and `unchecked_u128`): the f32 is the low half of
`r1` (the caller loads it with `r1 = *(u32 *)…`, but the spec reads only the low half), and
the u128 comes back in two halves, the low one in `r0` and the high one in `r2`, as
`__udivti3` returns its quotient.

The bytecode, slots `e .. e + 37` of a program that holds `Builtins.Generated.Code.fixunssfti` from slot `e`
(`e` its first slot; every `lddw` takes two slots), with unsigned comparisons of `d`:

```
      r0 = r1 ; r0 <<= 40
      r2 = 0x8000000000000000 ll
      r0 |= r2                        ; m = (2^23 + f) · 2^40, implicit bit on bit 63
      r1 <<= 32                       ; h: the f32 bits on top (high half gone)
      r2 = 0xc080000000000000 ll
      r3 = r1 ; r3 += r2              ; d = h - 1.0·2^32 (wrapping); d >> 55 = E - 127
      r2 = 0x2000000000000000 ll
      if r2 > r3 goto ONE             ; 1 ≤ x < 2^64
      r4 = 0x4000000000000000 ll
      if r4 > r3 goto TWO             ; 2^64 ≤ x < ∞
      goto SAT
TWO:  r1 >>= 32 ; r1 <<= 41           ; m << 1 (the implicit bit shifted out)
      r3 >>= 55                       ; e = E - 127 ∈ [64, 127]
      r2 = r3 ; r2 ^= 64 ; r1 <<= r2  ; lo = (m << 1) << (e - 64)
      r3 ^= 127 ; r0 >>= r3           ; hi = m >> (127 - e)
      r2 = r0 ; r0 = r1
      goto EXIT
ONE:  r3 >>= 55 ; r3 ^= 63
      r0 >>= r3                       ; lo = m >> (190 - E), as __fixunssfdi
      r2 = 0
      goto EXIT
SAT:  r2 = -1
      if r3 == r4 goto L5             ; +∞                                -> u128::MAX
      r2 = 0                          ; x < 1, NaN, and every negative    -> 0
L5:   r0 = r2
EXIT: exit
```

Contract: `r2:r0` is Rust's saturating `x as u128` of the low half
(`Binary32.toNat128Sat`): truncation toward zero, NaN and negative values (including `-∞`
and `-0.5`) give 0, `+∞` gives `u128::MAX` (every finite f32 is below `2^128`). Rust's
`as u128` guards the call with `__gesf2`/`__gtsf2` and discards the result out of range;
`to_int_unchecked::<u128>` calls it unguarded.

The function is a leaf: no `call`/`callx` and no load or store.

Proof, in two layers:

1. `fixunssfti_impl`: the bytecode computes `fixunssftiLo`/`fixunssftiHi`
   (`Float/FixunssftiMath.lean`) (`vcgen_tac`).
2. `fixunssfti_eq` (same file): `fixunssftiHi x ++ fixunssftiLo x = toNat128Sat (f32Arg x)`
   for every `x`; the one-word path is `__fixunssfdi`'s (`fix32_conv`), the two-word path
   `toi128_shl_zext` (`Float/ToI128Math.lean`).

No vacuity: `fixunssfti_not_wrong_post` refutes the post with the result plus one;
`fixunssfti_cu_two` shows that an input in `[2^64, ∞)` takes exactly 24 CUs, so
`fixunssfti_not_cu23` refutes the bound 23 with the input `2^64`.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `fixunssfti` is a leaf: it stays in its slots and calls nothing. -/
theorem fixunssfti_leaf : Generated.Code.fixunssfti.LeafOk := by leaf_ok

/-- `fixunssftiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixunssftiSpec_feasible (p : Program) (e : Nat) : fixunssftiSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- `fixunssftiSpec` with the post `r0 = fixunssftiLo r1 ∧ r2 = fixunssftiHi r1`: the
bytecode is the transcription. -/
def fixunssftiImplSpec : Spec :=
  { fixunssftiSpec with
    post := fun s s' => s'.regs 0 = fixunssftiLo (s.regs 1) ∧ s'.regs 2 = fixunssftiHi (s.regs 1) }

/-- Layer 1: the bytecode computes the transcription within 24 CUs. -/
theorem fixunssfti_impl_local : Satisfies Generated.Code.fixunssfti.prog 0 fixunssftiImplSpec := by
  vcgen_tac [fixunssftiImplSpec, fixunssftiSpec, fixunssftiLo, fixunssftiHi]

/-- `fixunssfti_impl_local`, wherever a program holds the code. -/
theorem fixunssfti_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunssfti) :
    Satisfies p e fixunssftiImplSpec :=
  fixunssfti_impl_local.at_leaf fixunssfti_leaf h (by pc_free)

/-- The semantics of `__fixunssfti`, the same for every build: `fixunssftiSpec` without its
bound (`Builtins/Correct.lean`). -/
def fixunssftiSem : SemSpec := fixunssftiSpec.sem

/-- `__fixunssfti` meets `fixunssftiSpec`: `fixunssfti_impl` and `fixunssfti_eq`. -/
theorem fixunssfti_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunssfti) :
    Verified p e (fixunssftiSem.withBound fixunssftiSpec.cuBound) :=
  show Verified p e fixunssftiSpec from {
  sat := (fixunssfti_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixunssftiImplSpec, fixunssftiSpec] at h ⊢
      rw [h.1, h.2, fixunssfti_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fixunssftiSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixunssfti` must meet `fixunssftiSem`: this one does (within the
harness bound). -/
theorem fixunssfti_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunssfti) : Correct p e fixunssftiSem :=
  (fixunssfti_verified_at p e h).correct

/-! ## No vacuity -/

/-- An input on the two-word path (`2^64 ≤ x < ∞`) takes exactly 24 CUs. -/
def fixunssftiCuSpec : Spec :=
  { fixunssftiSpec with
    pre := fun s => 24 ≤ s.cu ∧ 0x2000000000000000#64 ≤ s.regs 1 <<< 32 + 0xc080000000000000#64 ∧
      s.regs 1 <<< 32 + 0xc080000000000000#64 < 0x4000000000000000#64
    post := fun s s' => s'.cu + 24 = s.cu }

theorem fixunssfti_cu_two_local : Satisfies Generated.Code.fixunssfti.prog 0 fixunssftiCuSpec := by
  vcgen_tac [fixunssftiCuSpec, fixunssftiSpec]

/-- `fixunssfti_cu_two_local`, wherever a program holds the code. -/
theorem fixunssfti_cu_two_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunssfti) :
    Satisfies p e fixunssftiCuSpec :=
  fixunssfti_cu_two_local.at_leaf fixunssfti_leaf h (by pc_free)

/-- A concrete call: the operand `2^64` (`0x5f800000`), 24 CUs. -/
def fixunssftiWitnessAt (e : Nat) : State := argState e 24 0x5f800000#64 0 0 0

/-- The conversion plus one. -/
def fixunssftiPostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = Binary32.toNat128Sat (f32Arg (s.regs 1)) + 1

theorem fixunssfti_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunssfti) :
    ¬ Correct p e
      { fixunssftiSem with post := fixunssftiPostPlusOne } :=
  have hp : fixunssftiSpec.pre (fixunssftiWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fixunssftiSpec) (fixunssfti_verified_at p e h).sat
    (fixunssfti_verified_at p e h).cuIndep (fixunssftiWitnessAt e) (fun _ => hp) (fun _ => hp) rfl
    (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [fixunssftiSpec, fixunssftiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem fixunssfti_not_cu23_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunssfti) :
    ¬ Satisfies p e { fixunssftiSpec with cuBound := fun _ => 23 } :=
  (fixunssfti_cu_two_at p e h).refute_cu (fixunssftiWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
