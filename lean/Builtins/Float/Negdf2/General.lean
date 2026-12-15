import Sbpf.VcgenTac
import Builtins.Generated.Code.Negdf2
import Builtins.Contains
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Float.Negdf2.Spec
import Builtins.Correct

/-!
# `__negdf2`: f64 negation (proved, for any program that holds its code)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the operand is
passed as its IEEE-754 bit pattern in `r1`, and the result comes back in `r0`; the
wrapper reaches it through `callx` (the call site `Generated/Entries.lean` records).

The bytecode (`Builtins.Generated.Code.negdf2`, slots `e .. e + 4` of a program that holds it
from slot `e`; 4 instructions, the `lddw` taking two slots):

```
r0 = r1
r1 = 0x8000000000000000 ll
r0 ^= r1
exit
```

Spec: `r0 = r1 ^^^ 0x8000_0000_0000_0000`: the sign bit flipped, NaN payloads included.
No precondition, an empty footprint, and exactly 4 CUs (one per executed instruction,
`lddw` included).

`negdf2Spec_post_neg` restates the post as `Ieee754.Binary64.neg`, the name the other
float specs use. It is `Iff.rfl`: the reference model defines `neg` as the same XOR, so
it is a renaming, not a check of the bytecode or of `neg` against IEEE-754 negation.
That `neg` flips exactly the sign bit is a fact about the encoding that the model takes as
its definition.

Every theorem here is about any program `p` that holds the code from a slot `e`
(`Contains p e Code.negdf2`): the proofs run on the code alone (`Code.negdf2.prog`, from slot
0) and move to `p` (`Satisfies.at_leaf`). `Builtins/Float/Negdf2.lean` states them for the
harness at its entry.

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `negdf2_not_wrong_post_at` refutes the post
with the result plus one, `negdf2_cu_exact_at` shows every run takes exactly 4 CUs, so
`negdf2_not_cu3_at` refutes the bound 3.
-/

namespace Builtins.Float

open Sbpf

/-- The post, in the reference model's name: `Ieee754.Binary64.neg` is defined as this
XOR, so this is `Iff.rfl` (a renaming, not a cross-check; see the module doc). -/
theorem negdf2Spec_post_neg (s s' : State) :
    negdf2Spec.post s s' ↔ s'.regs 0 = Ieee754.Binary64.neg (s.regs 1) := Iff.rfl

/-- The code of `__negdf2` is a leaf: it stays in its slots and calls nothing. -/
theorem negdf2_leaf : Generated.Code.negdf2.LeafOk := by leaf_ok

theorem negdf2_satisfies_local : Satisfies Generated.Code.negdf2.prog 0 negdf2Spec := by
  vcgen_tac [negdf2Spec]

theorem negdf2_satisfies_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.negdf2) :
    Satisfies p e negdf2Spec :=
  negdf2_satisfies_local.at_leaf negdf2_leaf h (by pc_free)

/-- The semantics of `__negdf2`, the same for every build: `negdf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def negdf2Sem : SemSpec := negdf2Spec.sem

theorem negdf2_verified_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.negdf2) :
    Verified p e (negdf2Sem.withBound negdf2Spec.cuBound) :=
  ⟨negdf2_satisfies_at p e h,
    feasible_of_entryState (cu := 4) (callEntry_frameOk (entryState_callEntry p _ _))
      (Nat.le_refl _),
    fun _ _ => rfl⟩

/-- Every build of `__negdf2` must meet `negdf2Sem`: this one does (within the harness bound). -/
theorem negdf2_correct_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.negdf2) :
    Correct p e negdf2Sem :=
  (negdf2_verified_at p e h).correct

/-! ## No vacuity -/

/-- Every run of `__negdf2` takes exactly 4 CUs (it is straight-line). -/
def negdf2CuSpec : Spec :=
  { negdf2Spec with pre := fun s => 4 ≤ s.cu, post := fun s s' => s'.cu + 4 = s.cu }

theorem negdf2_cu_exact_local : Satisfies Generated.Code.negdf2.prog 0 negdf2CuSpec := by
  vcgen_tac [negdf2CuSpec, negdf2Spec]

theorem negdf2_cu_exact_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.negdf2) :
    Satisfies p e negdf2CuSpec :=
  negdf2_cu_exact_local.at_leaf negdf2_leaf h (by pc_free)

/-- A concrete call at slot `e`: the operand `1.0` (`0x3ff0000000000000`), 4 CUs. -/
def negdf2WitnessAt (e : Nat) : State := argState e 4 0x3ff0000000000000#64 0 0 0

/-- The negation plus one. -/
def negdf2PostPlusOne (s s' : State) : Prop := s'.regs 0 = (s.regs 1 ^^^ 0x8000000000000000#64) + 1

theorem negdf2_not_wrong_post_at (p : Program) (e : Nat)
    (h : Contains p e Generated.Code.negdf2) :
    ¬ Correct p e { negdf2Sem with post := negdf2PostPlusOne } :=
  have hp : negdf2Spec.pre (negdf2WitnessAt e) :=
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _))
  Correct.refute_post (sp := negdf2Spec) (negdf2_verified_at p e h).sat
    (negdf2_verified_at p e h).cuIndep (negdf2WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [negdf2Spec, negdf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem negdf2_not_cu3_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.negdf2) :
    ¬ Satisfies p e { negdf2Spec with cuBound := fun _ => 3 } :=
  (negdf2_cu_exact_at p e h).refute_cu (negdf2WitnessAt e)
    (callEntry_frameOk (argState_callEntry p _ _ _ _ _ _)) (show 4 ≤ 4 from Nat.le_refl _) rfl
    (argState_frames _ _ _ _ _ _) (by decide_pc) (by decide_pc) (fun _ h => h) (by decide_pc)

end Builtins.Float
