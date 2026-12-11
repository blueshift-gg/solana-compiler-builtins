import Builtins.Mem.Memcmp.Worst

/-! # `memcmp`: exact cost of the worst inputs, word loop, `16 ≤ n < 24`

`memcmp_cu_worst_word2`: for every `n` with `n / 8 = 2`, the worst input of
`Memcmp/Worst.lean` (1 equal word, then a word that differs in its last byte,
`d = 15`) uses exactly `memcmpCost n = 187` CUs. One `k` per module
(`WorstWord.lean`, `WorstWord2.lean`, `WorstWord3.lean`, `WorstWord4.lean`), to keep each
module under about 3.5 GB. -/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

memcmp_worst memcmp_cu_worst_word2 "memcmp" 16 23 15 [0, 8] [8, 9, 10, 11, 12, 13, 14, 15]

end Builtins.Mem
