import Builtins.Float.Addsf3.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `__addsf3` in the harness

The link of `__addsf3`'s proofs (`Builtins/Float/Addsf3/General.lean` and the layer 1,
`Addsf3/Layer1.lean`, about any program that holds its code) to the harness program: its entry
(`Generated/Entries.lean`), that the harness holds the code there (`addsf3_contains`, decided on
the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf Ieee754

/-- The entry slot of `__addsf3` in the harness program (`Generated/Entries.lean`). -/
def addsf3Entry : Nat := (Generated.entry "addsf3").getD 0

-- The extraction found the entry (otherwise `addsf3Entry` would be the `getD` default).
#guard (Generated.entry "addsf3").isSome

/-- The harness holds the code of `__addsf3` at its entry. -/
theorem addsf3_contains : Contains Generated.program addsf3Entry Generated.Code.addsf3 :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- `__addsf3` computes `addsfImpl r1 r2` into `r0`, writes no memory, and takes at most
87 CUs. -/
theorem Addsf3.addsf_impl :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "addsf3").getD 0)
      Addsf3.addsfImplSpec :=
  Addsf3.addsf_impl_at _ _ addsf3_contains

/-- `__addsf3` meets `addsf3Spec`. -/
theorem addsf3_verified :
    Verified Generated.program addsf3Entry (addsf3Sem.withBound addsf3Spec.cuBound) :=
  addsf3_verified_at _ _ addsf3_contains

/-- Every build of `__addsf3` must meet `addsf3Sem`: this one does (within the harness bound). -/
theorem addsf3_correct : Correct Generated.program addsf3Entry addsf3Sem :=
  addsf3_verified.correct

/-- The post with the result plus one fails on `1.0 + 2.0` (the result is not a NaN). -/
theorem addsf3_not_wrong_post :
    ¬ Correct Generated.program addsf3Entry { addsf3Sem with post := addsf3PostPlusOne } :=
  addsf3_not_wrong_post_at _ _ addsf3_contains

/-- No spec bound below 87 holds: the worst input runs out of 86 CUs, so the spec's bound
is tight. -/
theorem addsf3_not_cu86 :
    ¬ Satisfies Generated.program addsf3Entry { addsf3Spec with cuBound := fun _ => 86 } :=
  addsf3_not_cu86_at _ _ addsf3_contains

end Builtins.Float
