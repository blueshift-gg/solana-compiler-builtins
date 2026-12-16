import Builtins.Mem.Memcpy.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `memcpy` in the harness

The link of `memcpy`'s proofs (`Builtins/Mem/Memcpy/General.lean`, about any program that
holds its code) to the harness program: its entry (`Generated/Entries.lean`), that the harness
holds the code there (`memcpy_contains`, decided on the bytes), and each theorem at that entry.
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memcpy").isSome

/-- The harness holds the code of `memcpy` at its entry. -/
theorem memcpy_contains :
    Contains Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0)
      Generated.Code.memcpy :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem memcpy_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) (memcpySem.withBound memcpySpec.cuBound) :=
  memcpy_verified_at _ _ memcpy_contains

/-- Every build of `memcpy` must meet `memcpySem`: this one does (within the harness bound). -/
theorem memcpy_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySem :=
  memcpy_verified.correct

theorem memcpy_cu_exact :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpyCuSpec :=
  memcpy_cu_exact_at _ _ memcpy_contains

theorem memcpy_not_wrong_byte :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySemWrongByte :=
  memcpy_not_wrong_byte_at _ _ memcpy_contains

/-- `n = 2`, disjoint: 11 CUs. -/
theorem memcpy_not_tight_inline :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecTightInline :=
  memcpy_not_tight_inline_at _ _ memcpy_contains

/-- `n = 3`, disjoint (the syscall): 18 CUs. -/
theorem memcpy_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecTightSys :=
  memcpy_not_tight_sys_at _ _ memcpy_contains

/-- `n = 3`, `dst = src` (the early return): 3 CUs. -/
theorem memcpy_not_tight_same :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecTightSame :=
  memcpy_not_tight_same_at _ _ memcpy_contains

/-- `memcpy(src + 1, src, 3)` faults: for `n > 2` and `dst ≠ src` the bytecode calls
`sol_memcpy_`, which rejects the overlapping copy. So the pre cannot allow overlap. -/
theorem memcpy_not_overlap :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcpy").getD 0) memcpySpecOverlap :=
  memcpy_not_overlap_at _ _ memcpy_contains

end Builtins.Mem
