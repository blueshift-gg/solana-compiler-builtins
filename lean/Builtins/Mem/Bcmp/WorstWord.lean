import Builtins.Mem.Memcmp.Worst

/-! # `bcmp`: exact cost of the worst inputs, word loop, `8 ≤ n < 16`

`bcmp_cu_worst_word1`: for every `n` with `n / 8 = 1`, the worst input of
`Memcmp/Worst.lean` (a word that differs in its last byte,
`d = 7`) uses exactly `memcmpCost n = 132` CUs (`bcmp` has the same body at its own entry; see `Bcmp.lean`). One `k` per module
(`WorstWord.lean`, `WorstWord2.lean`, `WorstWord3.lean`, `WorstWord4.lean`), to keep each
module under about 3.5 GB. -/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

memcmp_worst bcmp_cu_worst_word1 "bcmp" 8 15 7 [0] [0, 1, 2, 3, 4, 5, 6, 7]

end Builtins.Mem
