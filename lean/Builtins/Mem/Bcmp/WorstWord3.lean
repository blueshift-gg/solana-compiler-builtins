import Builtins.Mem.Memcmp.Worst

/-! # `bcmp`: exact cost of the worst inputs, word loop, `24 ≤ n < 32`

`bcmp_cu_worst_word3`: for every `n` with `n / 8 = 3`, the worst input of
`Memcmp/Worst.lean` (2 equal words, then a word that differs in its last byte,
`d = 23`) uses exactly `memcmpCost n = 242` CUs (`bcmp` has the same body at its own entry; see `Bcmp.lean`). One `k` per module
(`WorstWord.lean`, `WorstWord2.lean`, `WorstWord3.lean`, `WorstWord4.lean`), to keep each
module under about 3.5 GB. -/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

memcmp_worst bcmp_cu_worst_word3 "bcmp" 24 31 23 [0, 8, 16] [16, 17, 18, 19, 20, 21, 22, 23]

end Builtins.Mem
