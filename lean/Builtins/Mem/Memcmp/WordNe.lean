import Builtins.Mem.Memcmp.Annot

/-! # `memcmp`: the word loop's obligation, unequal words

The obligation of `memcmpAnnot` at the word loop (`e + 11`, `e` the entry of `memcmp`) for
the states where the two words compared are unequal (`¬ WordsEq`): with `memcmp_vc_word_eq`
(`WordEq.lean`) it is the word loop's `CutVC`. A module of its own, because it is the
largest obligation of `memcmp` (in one process with the rest, `memcmp` needed about 5 GB). -/

namespace Builtins.Mem

open Sbpf

-- About 300-500k heartbeats (Lean 4.36); the cap leaves 4x headroom.
set_option maxHeartbeats 2000000 in
theorem memcmp_vc_word_ne :
    CutVCIf Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpSpec
      (memcmpAnnot ((Builtins.Generated.entry "memcmp").getD 0))
      ((Builtins.Generated.entry "memcmp").getD 0 + 11) fun s0 s => ¬ WordsEq s0 s := by
  memcmp_run
  memcmp_word_tac case

end Builtins.Mem
