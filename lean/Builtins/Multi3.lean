import Builtins.Multi3.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__multi3` in the harness

The link of `__multi3`'s proofs (`Builtins/Multi3/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`multi3_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins

open Sbpf

/-- The entry slot of `__multi3` in the harness program (`Generated/Entries.lean`). -/
def multi3Entry : Nat := (Generated.entry "multi3").getD 0

-- The extraction found the entry (otherwise `multi3Entry` would be the `getD` default).
#guard (Generated.entry "multi3").isSome

/-- The harness holds the code of `__multi3` at its entry. -/
theorem multi3_contains : Contains Generated.program multi3Entry Generated.Code.multi3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__multi3` meets `multi3Spec`. -/
theorem multi3_satisfies : Satisfies Generated.program multi3Entry multi3Spec :=
  multi3_satisfies_at _ _ multi3_contains

theorem multi3_cu_exact : Satisfies Generated.program multi3Entry multi3CuSpec :=
  multi3_cu_exact_at _ _ multi3_contains

/-- A concrete call: `a = 0x0123456789abcdef_fedcba9876543210`,
`b = 0xdeadbeefcafebabe_0f1e2d3c4b5a6978`, 36 CUs (`multi3WitnessAt`). -/
def multi3Witness : State :=
  argState multi3Entry 36 0xfedcba9876543210#64 0x0123456789abcdef#64 0x0f1e2d3c4b5a6978#64
    0xdeadbeefcafebabe#64

/-- The run on `multi3Witness` returns `a * b mod 2^128`, written out as a literal
(computed outside Lean: `0x07ddb3b0561c5981_9aacd00449a00780`), in exactly 36 CUs. -/
theorem multi3_run_example :
    ∃ n s', runRet Generated.program n multi3Witness = .exit s' ∧
      s'.regs 2 = 0x07ddb3b0561c5981#64 ∧ s'.regs 0 = 0x9aacd00449a00780#64 ∧
      s'.cu + 36 = multi3Witness.cu :=
  multi3_run_example_at _ _ multi3_contains

theorem multi3_verified :
    Verified Generated.program multi3Entry (multi3Sem.withBound multi3Spec.cuBound) :=
  multi3_verified_at _ _ multi3_contains

/-- Every build of `__multi3` must meet `multi3Sem`: this one does (within the harness bound). -/
theorem multi3_correct : Correct Generated.program multi3Entry multi3Sem :=
  multi3_correct_at _ _ multi3_contains

theorem multi3_not_wrong_post :
    ¬ Correct Generated.program multi3Entry { multi3Sem with post := multi3PostPlusOne } :=
  multi3_not_wrong_post_at _ _ multi3_contains

theorem multi3_not_cu35 :
    ¬ Satisfies Generated.program multi3Entry { multi3Spec with cuBound := fun _ => 35 } :=
  multi3_not_cu35_at _ _ multi3_contains

end Builtins
