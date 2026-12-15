import Sbpf.VcgenTac
import Builtins.Float.Entry
import Builtins.Float.FixunsdftiMath
import Builtins.Witness
import Builtins.Float.Fixunsdfti.Spec
import Builtins.Correct
import Builtins.Generated.Code.Fixunsdfti
import Builtins.Contains

/-!
# `__fixunsdfti`: f64 to u128 (proved, for any program that holds its code)

ABI (`libcall-probe`'s `f64_::to_u128` and `unchecked_u128`): the f64 is passed as its bit
pattern in `r1`, and the u128 comes back in two halves, the low one in `r0` and the high
one in `r2` (`*(u64 *)(r10 - 24) = r2; *(u64 *)(r10 - 32) = r0` after the call), as
`__udivti3` returns its quotient.

The bytecode, slots `e .. e + 38` of a program that holds `Builtins.Generated.Code.fixunsdfti` from slot `e`
(`e` its first slot; every `lddw` takes two slots), with unsigned comparisons of the
bit pattern `x`:

```
      r3 = r1 ; r3 <<= 11
      r2 = 0x8000000000000000 ll
      r3 |= r2                        ; m = (2^52 + f) · 2^11, implicit bit on bit 63
      r2 = 0x43f0000000000000 ll
      if r2 > r1 goto ONE             ; x < 2^64
      r2 = 0x47f0000000000000 ll
      if r2 > r1 goto TWO             ; 2^64 ≤ x < 2^128
      goto SAT
TWO:  r0 = r1 ; r0 <<= 12             ; m << 1 (the implicit bit shifted out)
      r1 >>= 52 ; r1 += -1087         ; k = E - 1087 ∈ [0, 63]
      r0 <<= r1                       ; lo = (m << 1) << k
      r1 ^= 63 ; r3 >>= r1            ; hi = m >> (63 - k)
      r2 = r3
      goto EXIT
ONE:  r2 = 0
      r4 = 0x3ff0000000000000 ll
      r0 = 0
      if r4 > r1 goto EXIT            ; x < 1.0 (+0, positive below 1)  -> 0
      r1 >>= 52 ; r4 = 1086 ; r4 -= r1
      r3 >>= r4 ; r0 = r3             ; lo = m >> (1086 - E), as __fixunsdfdi
      goto EXIT
SAT:  r2 = -1
      r3 = 0x7ff0000000000001 ll
      if r3 > r1 goto L5              ; 2^128 ≤ x ≤ +∞                    -> u128::MAX
      r2 = 0                          ; NaN, and every negative          -> 0
L5:   r0 = r2
EXIT: exit
```

Contract: `r2:r0` is Rust's saturating `a as u128` (`Binary64.toNat128Sat`): truncation
toward zero, NaN and negative values (including `-∞` and `-0.5`) give 0, values `≥ 2^128`
and `+∞` give `u128::MAX`. Rust's `as u128` guards the call with `__gedf2`/`__gtdf2` and
discards the result out of range; `to_int_unchecked::<u128>` calls it unguarded.

The function is a leaf: no `call`/`callx` and no load or store.

Proof, in two layers:

1. `fixunsdfti_impl`: the bytecode computes `fixunsdftiLo`/`fixunsdftiHi`
   (`Float/FixunsdftiMath.lean`), a `BitVec 64` transcription of each half whose `if`s
   are the bytecode's comparisons (`vcgen_tac`).
2. `fixunsdfti_eq` (same file): `fixunsdftiHi x ++ fixunsdftiLo x = toNat128Sat x` for
   every bit pattern; the two-word path is `toi128_shl_zext` (`Float/ToI128Math.lean`).

No vacuity: `fixunsdfti_not_wrong_post` refutes the post with the result plus one;
`fixunsdfti_cu_two` shows that an input in `[2^64, 2^128)` takes exactly 18 CUs (the
one-word path costs as much), so `fixunsdfti_not_cu17` refutes the bound 17 with the
input `2^64`.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `fixunsdfti` is a leaf: it stays in its slots and calls nothing. -/
theorem fixunsdfti_leaf : Generated.Code.fixunsdfti.LeafOk := by leaf_ok

/-- `fixunsdftiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixunsdftiSpec_feasible (p : Program) (e : Nat) : fixunsdftiSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- `fixunsdftiSpec` with the post `r0 = fixunsdftiLo r1 ∧ r2 = fixunsdftiHi r1`: the
bytecode is the transcription. -/
def fixunsdftiImplSpec : Spec :=
  { fixunsdftiSpec with
    post := fun s s' => s'.regs 0 = fixunsdftiLo (s.regs 1) ∧ s'.regs 2 = fixunsdftiHi (s.regs 1) }

/-- Layer 1: the bytecode computes the transcription within 18 CUs. -/
theorem fixunsdfti_impl_local : Satisfies Generated.Code.fixunsdfti.prog 0 fixunsdftiImplSpec := by
  vcgen_tac [fixunsdftiImplSpec, fixunsdftiSpec, fixunsdftiLo, fixunsdftiHi]

/-- `fixunsdfti_impl_local`, wherever a program holds the code. -/
theorem fixunsdfti_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfti) :
    Satisfies p e fixunsdftiImplSpec :=
  fixunsdfti_impl_local.at_leaf fixunsdfti_leaf h (by pc_free)

/-- The semantics of `__fixunsdfti`, the same for every build: `fixunsdftiSpec` without its
bound (`Builtins/Correct.lean`). -/
def fixunsdftiSem : SemSpec := fixunsdftiSpec.sem

/-- `__fixunsdfti` meets `fixunsdftiSpec`: `fixunsdfti_impl` and `fixunsdfti_eq`. -/
theorem fixunsdfti_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfti) :
    Verified p e (fixunsdftiSem.withBound fixunsdftiSpec.cuBound) :=
  show Verified p e fixunsdftiSpec from {
  sat := (fixunsdfti_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixunsdftiImplSpec, fixunsdftiSpec] at h ⊢
      rw [h.1, h.2, fixunsdfti_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fixunsdftiSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixunsdfti` must meet `fixunsdftiSem`: this one does (within the
harness bound). -/
theorem fixunsdfti_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfti) : Correct p e fixunsdftiSem :=
  (fixunsdfti_verified_at p e h).correct

/-! ## No vacuity -/

/-- An input in `[2^64, 2^128)` (as bit patterns) takes the two-word path: exactly 18 CUs. -/
def fixunsdftiCuSpec : Spec :=
  { fixunsdftiSpec with
    pre := fun s => 18 ≤ s.cu ∧ 0x43f0000000000000#64 ≤ s.regs 1 ∧
      s.regs 1 < 0x47f0000000000000#64
    post := fun s s' => s'.cu + 18 = s.cu }

theorem fixunsdfti_cu_two_local : Satisfies Generated.Code.fixunsdfti.prog 0 fixunsdftiCuSpec := by
  vcgen_tac [fixunsdftiCuSpec, fixunsdftiSpec]

/-- `fixunsdfti_cu_two_local`, wherever a program holds the code. -/
theorem fixunsdfti_cu_two_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfti) :
    Satisfies p e fixunsdftiCuSpec :=
  fixunsdfti_cu_two_local.at_leaf fixunsdfti_leaf h (by pc_free)

/-- A concrete call: the operand `2^64` (`0x43f0000000000000`), 18 CUs. -/
def fixunsdftiWitnessAt (e : Nat) : State := argState e 18 0x43f0000000000000#64 0 0 0

/-- The conversion plus one. -/
def fixunsdftiPostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = Binary64.toNat128Sat (s.regs 1) + 1

theorem fixunsdfti_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfti) :
    ¬ Correct p e
      { fixunsdftiSem with post := fixunsdftiPostPlusOne } :=
  have hp : fixunsdftiSpec.pre (fixunsdftiWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fixunsdftiSpec) (fixunsdfti_verified_at p e h).sat
    (fixunsdfti_verified_at p e h).cuIndep (fixunsdftiWitnessAt e) (fun _ => hp) (fun _ => hp) rfl
    (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [fixunsdftiSpec, fixunsdftiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem fixunsdfti_not_cu17_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfti) :
    ¬ Satisfies p e { fixunsdftiSpec with cuBound := fun _ => 17 } :=
  (fixunsdfti_cu_two_at p e h).refute_cu (fixunsdftiWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
