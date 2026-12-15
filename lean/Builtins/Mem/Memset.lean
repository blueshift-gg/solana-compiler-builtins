import Builtins.Mem.Memset.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `memset` in the harness

The link of `memset`'s proofs (`Builtins/Mem/Memset/General.lean`, about any program that
holds its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness
holds the code there (`memset_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memset").isSome

/-- The harness holds the code of `memset` at its entry. -/
theorem memset_contains :
    Contains Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0)
      Generated.Code.memset :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

/-- The bytecode of `memset` meets `memsetSpec`. -/
theorem memset_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) (memsetSem.withBound memsetSpec.cuBound) :=
  memset_verified_at _ _ memset_contains

/-- Every build of `memset` must meet `memsetSem`: this one does (within the harness bound). -/
theorem memset_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSem :=
  memset_verified.correct

theorem memset_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetCuSpec :=
  memset_cu_exact_at _ _ memset_contains

theorem memset_not_wrong_byte :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSemWrongByte :=
  memset_not_wrong_byte_at _ _ memset_contains

/-- `n = 2` takes 9 CUs. -/
theorem memset_not_tight_inline :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSpecTightInline :=
  memset_not_tight_inline_at _ _ memset_contains

/-- `n = 3` (the syscall) takes 17 CUs. -/
theorem memset_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memset").getD 0) memsetSpecTightSys :=
  memset_not_tight_sys_at _ _ memset_contains

end Builtins.Mem
