import Sbpf.VcgenTac
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Float.FixunsdfdiMath
import Builtins.Witness
import Builtins.Generated.Code.Fixunsdfdi
import Builtins.Contains
import Builtins.Float.Fixunsdfdi.Spec
import Builtins.Correct

/-!
# `__fixunsdfdi`: f64 to u64 (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): `a` is passed as
its IEEE-754 bit pattern in `r1` (`ldxdw r1, [r10 - 0x18]` right before the `callx r9`
at slot 183), and the u64 result comes back in `r0` (stored with
`stxdw [r10 - 0x10], r0` right after the call).

The bytecode, slots `e .. e + 23` of a program that holds `Builtins.Generated.Code.fixunsdfdi`
(`e` the slot from which a program holds `Builtins.Generated.Code.fixunsdfdi`; every `lddw` takes two slots), with unsigned comparisons of the
bit pattern:

```
      r0 = 0
      r2 = 0x3ff0000000000000 ll
      if r2 > r1 goto EXIT            ; x < 1.0 (+0, positive below 1)    -> 0
      r2 = 0x43f0000000000000 ll
      if r2 > r1 goto CONV            ; 1.0 ≤ x < 2^64
      r0 = -1
      r2 = 0x7ff0000000000001 ll
      if r2 > r1 goto EXIT            ; 2^64 ≤ x ≤ +∞                     -> u64::MAX
      r0 = 0
      goto EXIT                       ; NaN, and every negative            -> 0
CONV: r2 = r1
      r2 >>= 52                       ; E, the biased exponent
      r3 = 0x43e
      r3 -= r2                        ; 1086 - E ∈ [0, 63]
      r1 <<= 11
      r2 = 0x8000000000000000 ll
      r1 |= r2                        ; m · 2^11, m = 2^52 + fraction
      r1 >>= r3
      r0 = r1
EXIT: exit
```

Contract: `r0` is Rust's saturating `a as u64` (`Binary64.toNat64Sat`): truncation toward
zero, NaN and negative values (including `-∞` and `-0.5`) give 0, values `≥ 2^64` and
`+∞` give `u64::MAX`. This pins the saturating behaviour `program-test` checks; the
libgcc contract leaves out-of-range inputs undefined.

The function is a leaf: no `call`/`callx` and no load or store, so its footprint is
empty and it needs no call-depth headroom.

Proof, in two layers:

1. `fixunsdfdi_impl`: the bytecode computes `fixImpl` (`Float/FixunsdfdiMath.lean`), a
   `BitVec 64` transcription whose `if`s are the bytecode's comparisons
   (`vcgen_tac`).
2. `fixImpl_eq` (`Float/FixunsdfdiMath.lean`): `fixImpl x = toNat64Sat x` for every bit
   pattern, by `Nat` reasoning on the exponent and the fraction.

`Satisfies.mono` combines them into `fixunsdfdi_verified`.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `fixunsdfdi_not_wrong_post` refutes the
post with the result plus one; `fixunsdfdi_cu_conv` shows that an input in `[1.0, 2^64)`
takes exactly 15 CUs (the conversion path, the longest), so `fixunsdfdi_not_cu14`
refutes the bound 14 with the input `1.0`.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Generated.Code.fixunsdfdi`): the layer-1 proofs run on the code alone
(`Generated.Code.fixunsdfdi.prog`, from slot 0) and move to `p` by `Satisfies.at_leaf`;
`Builtins/Float/Fixunsdfdi.lean` states them for the harness at its entry.
-/

namespace Builtins.Float

open Sbpf Ieee754.Binary64

/-- The code of `__fixunsdfdi` is a leaf: it stays in its slots and calls nothing. -/
theorem fixunsdfdi_leaf : Generated.Code.fixunsdfdi.LeafOk := by leaf_ok

/-- `fixunsdfdiSpec` is not vacuous: a real call entry meets its `pre` and bound (proved). -/
theorem fixunsdfdiSpec_feasible (p : Program) (e : Nat) : fixunsdfdiSpec.Feasible p e :=
  feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry p _ _)) (by decide_pc)

/-- `fixunsdfdiSpec` with the post `r0 = fixImpl r1`: the bytecode is the transcription. -/
def fixunsdfdiImplSpec : Spec :=
  { fixunsdfdiSpec with post := fun s s' => s'.regs 0 = fixImpl (s.regs 1) }

/-- The bytecode computes `fixImpl` within 15 CUs. -/
theorem fixunsdfdi_impl_local : Satisfies Generated.Code.fixunsdfdi.prog 0 fixunsdfdiImplSpec := by
  vcgen_tac [fixunsdfdiImplSpec, fixunsdfdiSpec, fixImpl]

/-- `fixunsdfdi_impl_local`, wherever a program holds the code. -/
theorem fixunsdfdi_impl_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfdi) : Satisfies p e fixunsdfdiImplSpec :=
  fixunsdfdi_impl_local.at_leaf fixunsdfdi_leaf h (by pc_free)

/-- The semantics of `__fixunsdfdi`, the same for every build: `fixunsdfdiSpec` without its bound
(`Builtins/Correct.lean`). -/
def fixunsdfdiSem : SemSpec := fixunsdfdiSpec.sem

/-- `__fixunsdfdi` meets `fixunsdfdiSpec`: `fixunsdfdi_impl` and `fixImpl_eq`. -/
theorem fixunsdfdi_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfdi) : Verified p e (fixunsdfdiSem.withBound fixunsdfdiSpec.cuBound) :=
  show Verified p e fixunsdfdiSpec from {
  sat := (fixunsdfdi_impl_at p e h).mono (fun _ h => h)
    (fun s s' _ h => by simp only [fixunsdfdiImplSpec, fixunsdfdiSpec] at h ⊢; rw [h, fixImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := (fixunsdfdiSpec_feasible p e)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__fixunsdfdi` must meet `fixunsdfdiSem`: this one does (within the harness bound). -/
theorem fixunsdfdi_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfdi) : Correct p e fixunsdfdiSem :=
  (fixunsdfdi_verified_at p e h).correct

/-! ## No vacuity -/

/-- An input in `[1.0, 2^64)` (as bit patterns) takes the conversion path: exactly
15 CUs. -/
def fixunsdfdiCuSpec : Spec :=
  { fixunsdfdiSpec with
    pre := fun s => 15 ≤ s.cu ∧ 0x3ff0000000000000#64 ≤ s.regs 1 ∧
      s.regs 1 < 0x43f0000000000000#64
    post := fun s s' => s'.cu + 15 = s.cu }

theorem fixunsdfdi_cu_conv_local : Satisfies Generated.Code.fixunsdfdi.prog 0 fixunsdfdiCuSpec := by
  vcgen_tac [fixunsdfdiCuSpec, fixunsdfdiSpec]

/-- `fixunsdfdi_cu_conv_local`, wherever a program holds the code. -/
theorem fixunsdfdi_cu_conv_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfdi) : Satisfies p e fixunsdfdiCuSpec :=
  fixunsdfdi_cu_conv_local.at_leaf fixunsdfdi_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `1.0` (`0x3ff0000000000000`), 15 CUs. -/
def fixunsdfdiWitnessAt (e : Nat) : State := argState e 15 0x3ff0000000000000#64 0 0 0

/-- The conversion plus one. -/
def fixunsdfdiPostPlusOne (s s' : State) : Prop := s'.regs 0 = toNat64Sat (s.regs 1) + 1

theorem fixunsdfdi_not_wrong_post_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfdi) :
    ¬ Correct p e
      { fixunsdfdiSem with post := fixunsdfdiPostPlusOne } :=
  have hp : fixunsdfdiSpec.pre (fixunsdfdiWitnessAt e) := (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := fixunsdfdiSpec) (fixunsdfdi_verified_at p e h).sat (fixunsdfdi_verified_at p e h).cuIndep (fixunsdfdiWitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [fixunsdfdiSpec, fixunsdfdiPostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem fixunsdfdi_not_cu14_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.fixunsdfdi) :
    ¬ Satisfies p e { fixunsdfdiSpec with cuBound := fun _ => 14 } :=
  (fixunsdfdi_cu_conv_at p e h).refute_cu (fixunsdfdiWitnessAt e) (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
    ⟨Nat.le_refl _, by decide_pc, by decide_pc⟩ rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float

