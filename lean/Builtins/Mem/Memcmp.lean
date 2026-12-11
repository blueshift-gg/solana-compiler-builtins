import Builtins.Mem.Memcmp.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `memcmp` in the harness

The link of `memcmp`'s proofs (`Builtins/Mem/Memcmp/General.lean` and the modules it imports,
about any program that holds its code) to the harness program: its entry
(`Generated/Entries.lean`), that the harness holds the code there (`memcmp_contains`, decided
on the bytes), and each theorem at that entry.
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "memcmp").isSome

/-- The harness holds the code of `memcmp` at its entry. -/
theorem memcmp_contains :
    Contains Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      Generated.Code.memcmp :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem memcmp_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      (memcmpSem.withBound memcmpSpec.cuBound) :=
  memcmp_verified_at _ _ memcmp_contains

/-- Every build of `memcmp` must meet `memcmpSem`: this one does (within the harness bound). -/
theorem memcmp_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSem :=
  memcmp_verified.correct

/-- The straight-line paths, `n = 0` and the syscall path `n > 32`, take exactly
`memcmpCost n` CUs. -/
theorem memcmp_cu_straight :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpCuSpec :=
  memcmp_cu_straight_at _ _ memcmp_contains

/-- The byte loop for `n = 1` with differing bytes takes 19 CUs. -/
theorem memcmp_cu_byte1 :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpCu1Spec :=
  memcmp_cu_byte1_at _ _ memcmp_contains

theorem memcmp_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      { memcmpSem with post := memcmpPostPlusOne } :=
  memcmp_not_wrong_post_at _ _ memcmp_contains

theorem memcmp_not_tight_zero :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightZero :=
  memcmp_not_tight_zero_at _ _ memcmp_contains

theorem memcmp_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightSys :=
  memcmp_not_tight_sys_at _ _ memcmp_contains

theorem memcmp_not_tight_byte :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightByte :=
  memcmp_not_tight_byte_at _ _ memcmp_contains

/-- Every worst input of the byte loop (`1 ≤ n ≤ 7`) uses exactly `memcmpCost n` CUs. -/
theorem memcmp_cu_worst_byte (n : Nat) (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      (memcmpCuWorstSpec n n (n - 1)) :=
  memcmp_cu_worst_byte_at _ _ memcmp_contains n h1 h7

/-- For `k = n / 8 = 1..4`, the worst input of the word loop uses exactly `memcmpCost n`
CUs for every `n` with `n / 8 = k` (`8 ≤ n ≤ 32`). -/
theorem memcmp_cu_worst_word (k : Nat) (h1 : 1 ≤ k) (h4 : k ≤ 4) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0)
      (memcmpCuWorstSpec (8 * k) (min (8 * k + 7) 32) (8 * k - 1)) :=
  memcmp_cu_worst_word_at _ _ memcmp_contains k h1 h4

/-- `memcmpCost` is tight at every length `k ≤ 2^32`, i.e. every length the pre admits
(`memcmpSpec_len_le`): one CU less at `n = k` fails. -/
theorem memcmp_not_tight_at (k : Nat) (hk : k ≤ 2 ^ 32) :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) (memcmpSpecTightAt k) :=
  memcmp_not_tight_at_at _ _ memcmp_contains k hk

/-- The word loop's bound one lower (`memcmpSpecTightWord`) fails, at `n = 8`. -/
theorem memcmp_not_tight_word :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpecTightWord :=
  memcmp_not_tight_word_at _ _ memcmp_contains

end Builtins.Mem
