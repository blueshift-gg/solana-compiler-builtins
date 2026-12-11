import Builtins.Float.Floor.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `floor` in the harness

The link of `floor`'s proofs (`Builtins/Float/Floor/General.lean`, about any program that holds
its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness holds
the code there (`floor_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Float

open Sbpf

/-- The entry slot of `floor` in the harness program (`Generated/Entries.lean`). -/
def floorEntry : Nat := (Generated.entry "floor").getD 0

-- The extraction found the entry (otherwise `floorEntry` would be the `getD` default).
#guard (Generated.entry "floor").isSome

/-- The harness holds the code of `floor` at its entry. -/
theorem floor_contains : Contains Generated.program floorEntry Generated.Code.floor :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- The bytecode computes `floorImpl` within 16 CUs. -/
theorem floor_impl : Satisfies Generated.program floorEntry floorImplSpec :=
  floor_impl_at _ _ floor_contains

/-- `floor` meets `floorSpec`: `floor_impl` and `floorImpl_eq`. -/
theorem floor_verified :
    Verified Generated.program floorEntry (floorSem.withBound floorSpec.cuBound) :=
  floor_verified_at _ _ floor_contains

/-- Every build of `floor` must meet `floorSem`: this one does (within the harness bound). -/
theorem floor_correct : Correct Generated.program floorEntry floorSem :=
  floor_verified.correct

theorem floor_cu_worst : Satisfies Generated.program floorEntry floorCuSpec :=
  floor_cu_worst_at _ _ floor_contains

theorem floor_not_wrong_post :
    ¬ Correct Generated.program floorEntry { floorSem with post := floorPostPlusOne } :=
  floor_not_wrong_post_at _ _ floor_contains

theorem floor_not_cu15 :
    ¬ Satisfies Generated.program floorEntry { floorSpec with cuBound := fun _ => 15 } :=
  floor_not_cu15_at _ _ floor_contains

end Builtins.Float
