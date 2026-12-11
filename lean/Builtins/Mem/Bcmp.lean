import Builtins.Mem.Bcmp.General
import Builtins.Generated.Entries
import Builtins.LinkHarness

/-!
# `bcmp` in the harness

The link of `bcmp`'s proofs (`Builtins/Mem/Bcmp/General.lean`, about any program that holds
its code, which is `memcmp`'s) to the harness program: its entry (`Generated/Entries.lean`),
that the harness holds the code there (`bcmp_contains`, decided on the bytes), and each
theorem at that entry.
-/

namespace Builtins.Mem

open Sbpf

-- The extraction found the entry (otherwise the proofs would be about slot 0, the
-- `getD` default).
#guard (Builtins.Generated.entry "bcmp").isSome

/-- The harness holds the code of `bcmp` at its entry. -/
theorem bcmp_contains :
    Contains Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      Generated.Code.bcmp :=
  contains_of_chunks _ rfl (by decide) (by decide +kernel)

theorem bcmp_verified :
    Verified Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      (bcmpSem.withBound bcmpSpec.cuBound) :=
  bcmp_verified_at _ _ bcmp_contains

/-- Every build of `bcmp` must meet `bcmpSem`: this one does (within the harness bound). -/
theorem bcmp_correct : Correct Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) bcmpSem :=
  bcmp_verified.correct

theorem bcmp_cu_straight :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCuSpec :=
  bcmp_cu_straight_at _ _ bcmp_contains

theorem bcmp_cu_byte1 :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCu1Spec :=
  bcmp_cu_byte1_at _ _ bcmp_contains

theorem bcmp_not_wrong_post :
    ¬ Correct Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSem with post := fun s s' => memcmpPostPlusOne s s' ∧
        ((s'.regs 0).setWidth 32 = 0 ↔ PrefixEq s.mem (s.regs 1) (s.regs 2) (s.regs 3).toNat) } :=
  bcmp_not_wrong_post_at _ _ bcmp_contains

theorem bcmp_not_tight_zero :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightZero.cuBound } :=
  bcmp_not_tight_zero_at _ _ bcmp_contains

theorem bcmp_not_tight_sys :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightSys.cuBound } :=
  bcmp_not_tight_sys_at _ _ bcmp_contains

theorem bcmp_not_tight_byte :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightByte.cuBound } :=
  bcmp_not_tight_byte_at _ _ bcmp_contains

theorem bcmp_not_tight_word :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpSpecTightWord.cuBound } :=
  bcmp_not_tight_word_at _ _ bcmp_contains

/-- Every worst input of the byte loop (`1 ≤ n ≤ 7`) uses exactly `memcmpCost n` CUs. -/
theorem bcmp_cu_worst_byte (n : Nat) (h1 : 1 ≤ n) (h7 : n ≤ 7) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      (memcmpCuWorstSpec n n (n - 1)) :=
  bcmp_cu_worst_byte_at _ _ bcmp_contains n h1 h7

/-- For `k = n / 8 = 1..4`, the worst input of the word loop uses exactly `memcmpCost n`
CUs for every `n` with `n / 8 = k` (`8 ≤ n ≤ 32`). -/
theorem bcmp_cu_worst_word (k : Nat) (h1 : 1 ≤ k) (h4 : k ≤ 4) :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      (memcmpCuWorstSpec (8 * k) (min (8 * k + 7) 32) (8 * k - 1)) :=
  bcmp_cu_worst_word_at _ _ bcmp_contains k h1 h4

/-- `memcmpCost` is tight for `bcmp` at every length `k ≤ 2^32` (every length the pre admits): one CU less at `n = k`
fails. -/
theorem bcmp_not_tight_at (k : Nat) (hk : k ≤ 2 ^ 32) :
    ¬ Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0)
      { bcmpSpec with cuBound := memcmpCostTightAt k } :=
  bcmp_not_tight_at_at _ _ bcmp_contains k hk

end Builtins.Mem
