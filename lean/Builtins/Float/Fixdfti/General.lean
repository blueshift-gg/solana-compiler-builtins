import Sbpf.VcgenTac
import Builtins.Float.Entry
import Builtins.Float.FixdftiMath
import Builtins.Witness
import Builtins.Float.Fixdfti.Spec
import Builtins.Correct
import Builtins.Generated.Code.Fixdfti
import Builtins.Contains

/-!
# `__fixdfti`: f64 to i128 (proved, for any program that holds its code)

ABI (`libcall-probe`'s `f64_::to_i128`): the f64 is passed as its bit pattern in `r1`, and
the i128 comes back in two halves, the low one in `r0` and the high one in `r2`, as
`__divti3` returns its quotient.

The bytecode, slots `e .. e + 60` of a program that holds `Builtins.Generated.Code.fixdfti` from slot `e` (`e` its first slot;
every `lddw` takes two slots), with unsigned comparisons of `a = x << 1` (`|x|`'s bits,
doubled):

```
      r3 = r1 ; r3 s>>= 63            ; s: all ones if negative, else 0
      r4 = r1 ; r4 <<= 1              ; a
      r2 = 0x87e0000000000000 ll
      if r2 > r4 goto ONE             ; |x| < 2^64
      r2 = 0x8fc0000000000000 ll
      if r2 > r4 goto TWO             ; 2^64 ≤ |x| < 2^127
      goto SAT
TWO:  r1 <<= 10
      r2 = 0x3ffffffffffffc00 ll
      r1 &= r2
      r2 = 0x4000000000000000 ll
      r1 |= r2                        ; m = (2^52 + f) · 2^10, implicit bit on bit 62
      r1 ^= r3 ; r1 -= r3             ; sm = (m ^ s) - s: ±m
      r4 >>= 53 ; r4 += -1086         ; k = E - 1086 ∈ [1, 63]
      r3 = r4 ; r3 ^= 63
      r2 = r1 ; r2 s>>= r3            ; hi = sm >> (63 - k) (arithmetic)
      r1 <<= 1 ; r1 <<= r4 ; r0 = r1  ; lo = (sm << 1) << k
      goto EXIT
ONE:  r2 = 0
      r5 = 0x7fe0000000000000 ll
      r0 = 0
      if r5 > r4 goto EXIT            ; |x| < 1                          -> 0
      r4 >>= 53 ; r2 = 1086 ; r2 -= r4
      r1 <<= 11
      r4 = 0x8000000000000000 ll
      r1 |= r4 ; r1 >>= r2            ; r = |x| truncated, as __fixdfdi
      r1 ^= r3 ; r1 -= r3             ; lo = (r ^ s) - s
      r2 = r3 ; r0 = r1               ; hi = s
      goto EXIT
SAT:  r2 = 0
      r1 = 0xffe0000000000001 ll
      r0 = 0
      if r1 > r4 goto MAX             ; 2^127 ≤ |x| ≤ ∞
      goto EXIT                       ; NaN                              -> 0
MAX:  r1 = 0x7fffffffffffffff ll
      r2 = r3 ; r2 ^= r1              ; hi = i64::MAX ^ s
      r3 ^= -1 ; r0 = r3              ; lo = !s: i128::MAX, or i128::MIN if negative
EXIT: exit
```

Contract: `r2:r0` is Rust's saturating `x as i128` (`Binary64.toInt128Sat`): truncation
toward zero, NaN to 0, magnitudes `≥ 2^127` and `±∞` to `i128::MAX` or `i128::MIN` by the
sign. Rust's `as i128` guards the call with `__gedf2`, `__gtdf2` and `__unorddf2` and
discards the result out of range; the spec pins it anyway.

The function is a leaf: no `call`/`callx` and no load or store.

Proof, in two layers:

1. `fixdfti_impl`: the bytecode computes `fixdftiLo`/`fixdftiHi` (`Float/FixdftiMath.lean`)
   (`vcgen_tac`).
2. `fixdfti_eq` (same file): `fixdftiHi x ++ fixdftiLo x = toInt128Sat x` for every `x`,
   through `__fixunsdfti`'s transcription of `|x|` (`fixdfti_eq_abs`, `fixunsdfti_eq`)
   and the model's `as i128` through its `as u128` of `|x|` (`fixdfti_toInt128Sat_eq`).
   On the two-word path the negation is that of the significand (`toi128_shl_sext`).

No vacuity: `fixdfti_not_wrong_post` refutes the post with the result plus one;
`fixdfti_cu_two` shows that an input on the two-word path takes exactly 26 CUs, so
`fixdfti_not_cu25` refutes the bound 25 with the input `-2^64`.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The code of `fixdfti` is a leaf: it stays in its slots and calls nothing. -/
theorem fixdfti_leaf : Generated.Code.fixdfti.LeafOk := by leaf_ok

/-- `fixdftiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixdftiSpec_feasible (p : Program) (e : Nat) : fixdftiSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- `fixdftiSpec` with the post `r0 = fixdftiLo r1 ∧ r2 = fixdftiHi r1`: the bytecode is
the transcription. -/
def fixdftiImplSpec : Spec :=
  { fixdftiSpec with
    post := fun s s' => s'.regs 0 = fixdftiLo (s.regs 1) ∧ s'.regs 2 = fixdftiHi (s.regs 1) }

/-- Layer 1: the bytecode computes the transcription within 26 CUs. -/
theorem fixdfti_impl_local : Satisfies Generated.Code.fixdfti.prog 0 fixdftiImplSpec := by
  vcgen_tac [fixdftiImplSpec, fixdftiSpec, fixdftiLo, fixdftiHi, fixdftiSm]

/-- `fixdfti_impl_local`, wherever a program holds the code. -/
theorem fixdfti_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfti) :
    Satisfies p e fixdftiImplSpec :=
  fixdfti_impl_local.at_leaf fixdfti_leaf h (by pc_free)

/-- The semantics of `__fixdfti`, the same for every build: `fixdftiSpec` without its bound
(`Builtins/Correct.lean`). -/
def fixdftiSem : SemSpec := fixdftiSpec.sem

/-- `__fixdfti` meets `fixdftiSpec`: `fixdfti_impl` and `fixdfti_eq`. -/
theorem fixdfti_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfti) :
    Verified p e (fixdftiSem.withBound fixdftiSpec.cuBound) :=
  show Verified p e fixdftiSpec from {
  sat := (fixdfti_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [fixdftiImplSpec, fixdftiSpec] at h ⊢
      rw [h.1, h.2, fixdfti_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := fixdftiSpec_feasible p e
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixdfti` must meet `fixdftiSem`: this one does (within the harness
bound). -/
theorem fixdfti_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfti) : Correct p e fixdftiSem :=
  (fixdfti_verified_at p e h).correct

/-! ## No vacuity -/

/-- An input on the two-word path (`2^64 ≤ |x| < 2^127`) takes exactly 26 CUs. -/
def fixdftiCuSpec : Spec :=
  { fixdftiSpec with
    pre := fun s => 26 ≤ s.cu ∧ 0x87e0000000000000#64 ≤ s.regs 1 <<< 1 ∧
      s.regs 1 <<< 1 < 0x8fc0000000000000#64
    post := fun s s' => s'.cu + 26 = s.cu }

theorem fixdfti_cu_two_local : Satisfies Generated.Code.fixdfti.prog 0 fixdftiCuSpec := by
  vcgen_tac [fixdftiCuSpec, fixdftiSpec]

/-- `fixdfti_cu_two_local`, wherever a program holds the code. -/
theorem fixdfti_cu_two_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfti) :
    Satisfies p e fixdftiCuSpec :=
  fixdfti_cu_two_local.at_leaf fixdfti_leaf h (by pc_free)

/-- A concrete call: the operand `-2^64` (`0xc3f0000000000000`), 26 CUs. -/
def fixdftiWitnessAt (e : Nat) : State := argState e 26 0xc3f0000000000000#64 0 0 0

/-- The conversion plus one. -/
def fixdftiPostPlusOne (s s' : State) : Prop :=
  s'.regs 2 ++ s'.regs 0 = Binary64.toInt128Sat (s.regs 1) + 1

theorem fixdfti_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfti) :
    ¬ Correct p e { fixdftiSem with post := fixdftiPostPlusOne } :=
  have hp : fixdftiSpec.pre (fixdftiWitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fixdftiSpec) (fixdfti_verified_at p e h).sat (fixdfti_verified_at p e h).cuIndep
    (fixdftiWitnessAt e) (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _)
    fun _ s' h h' => by
      simp only [fixdftiSpec, fixdftiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem fixdfti_not_cu25_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixdfti) :
    ¬ Satisfies p e { fixdftiSpec with cuBound := fun _ => 25 } :=
  (fixdfti_cu_two_at p e h).refute_cu (fixdftiWitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
