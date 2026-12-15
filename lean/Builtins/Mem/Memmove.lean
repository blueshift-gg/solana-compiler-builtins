import Builtins.Mem.Memmove.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `memmove` in the harness

The link of `memmove`'s proofs (`Builtins/Mem/Memmove/General.lean`, about any program that
holds its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness
holds the code there (`memmove_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memmove").isSome

/-- The harness holds the code of `memmove` at its entry. -/
theorem memmove_contains :
    Contains Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0)
      Generated.Code.memmove :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem memmove_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) (memmoveSem.withBound memmoveSpec.cuBound) :=
  memmove_verified_at _ _ memmove_contains

/-- Every build of `memmove` must meet `memmoveSem`: this one does (within the harness bound). -/
theorem memmove_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSem :=
  memmove_verified.correct

theorem memmove_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveCuSpec :=
  memmove_cu_exact_at _ _ memmove_contains

theorem memmove_not_wrong_byte :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSemWrongByte :=
  memmove_not_wrong_byte_at _ _ memmove_contains

/-- `n = 2`, backward: 21 CUs. -/
theorem memmove_not_tight2 :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSpecTight2 :=
  memmove_not_tight2_at _ _ memmove_contains

/-- `n = 3` (the syscall): 16 CUs. -/
theorem memmove_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memmove").getD 0) memmoveSpecTightSys :=
  memmove_not_tight_sys_at _ _ memmove_contains

end Builtins.Mem
