import Sbpf.VcgenTac
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Ieee754.Binary64
import Builtins.Float.Entry
import Builtins.NoVacuity
import Builtins.Float.Negdf2.Spec
import Builtins.Correct

/-!
# `__negdf2`: f64 negation (proved)

ABI (the harness wrapper's call site, `llvm-objdump -d` of
`program-test/target/bpfel-unknown-none/release/libprogram_test.so`): the operand is
passed as its IEEE-754 bit pattern in `r1`, and the result comes back in `r0`; the
wrapper reaches it through `callx` (the call site `Generated/Entries.lean` records).

The bytecode, slots `e .. e + 4` of `Builtins.Generated.program` (`e = negdf2Entry`;
4 instructions, the `lddw` taking two slots):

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

No vacuity (semantic, `Sbpf/NoVacuity.lean`): `negdf2_not_wrong_post` refutes the post
with the result plus one, `negdf2_cu_exact` shows every run takes exactly 4 CUs, so
`negdf2_not_cu3` refutes the bound 3.
-/

namespace Builtins.Float

open Sbpf

/-- The post, in the reference model's name: `Ieee754.Binary64.neg` is defined as this
XOR, so this is `Iff.rfl` (a renaming, not a cross-check; see the module doc). -/
theorem negdf2Spec_post_neg (s s' : State) :
    negdf2Spec.post s s' ↔ s'.regs 0 = Ieee754.Binary64.neg (s.regs 1) := Iff.rfl

theorem negdf2_satisfies : Satisfies Generated.program negdf2Entry negdf2Spec := by
  vcgen_tac [negdf2Spec, negdf2Entry]

/-- The semantics of `__negdf2`, the same for every build: `negdf2Spec` without its bound
(`Builtins/Correct.lean`). -/
def negdf2Sem : SemSpec := negdf2Spec.sem

theorem negdf2_verified :
    Verified Generated.program negdf2Entry (negdf2Sem.withBound negdf2Spec.cuBound) :=
  ⟨negdf2_satisfies, feasible_of_entryState (cu := 4) (callEntry_frameOk (entryState_callEntry Generated.program _ _)) (Nat.le_refl _),
    fun _ _ => rfl⟩

/-- Every build of `__negdf2` must meet `negdf2Sem`: this one does (within the harness bound). -/
theorem negdf2_correct : Correct Generated.program negdf2Entry negdf2Sem :=
  negdf2_verified.correct

/-! ## No vacuity -/

/-- Every run of `__negdf2` takes exactly 4 CUs (it is straight-line). -/
def negdf2CuSpec : Spec :=
  { negdf2Spec with pre := fun s => 4 ≤ s.cu, post := fun s s' => s'.cu + 4 = s.cu }

theorem negdf2_cu_exact : Satisfies Generated.program negdf2Entry negdf2CuSpec := by
  vcgen_tac [negdf2CuSpec, negdf2Spec, negdf2Entry]

/-- A concrete call: the operand `1.0` (`0x3ff0000000000000`), 4 CUs. -/
def negdf2Witness : State := argState negdf2Entry 4 0x3ff0000000000000#64 0 0 0

/-- The negation plus one. -/
def negdf2PostPlusOne (s s' : State) : Prop := s'.regs 0 = (s.regs 1 ^^^ 0x8000000000000000#64) + 1

theorem negdf2_not_wrong_post :
    ¬ Correct Generated.program negdf2Entry { negdf2Sem with post := negdf2PostPlusOne } :=
  have hp : negdf2Spec.pre negdf2Witness := (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _))
  Correct.refute_post (sp := negdf2Spec) negdf2_verified.sat negdf2_verified.cuIndep negdf2Witness
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [negdf2Spec, negdf2PostPlusOne] at h h'
      rw [h] at h'
      simp at h'

theorem negdf2_not_cu3 :
    ¬ Satisfies Generated.program negdf2Entry { negdf2Spec with cuBound := fun _ => 3 } :=
  negdf2_cu_exact.refute_cu negdf2Witness (callEntry_frameOk (argState_callEntry Generated.program _ _ _ _ _ _)) (show 4 ≤ 4 from Nat.le_refl _) rfl
    (argState_frames _ _ _ _ _ _) (by decide) (by decide) (fun _ h => h) (by decide)

end Builtins.Float
