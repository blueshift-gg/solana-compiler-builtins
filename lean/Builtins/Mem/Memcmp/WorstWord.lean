import Builtins.Mem.Memcmp.Worst

/-! # `memcmp`: exact cost of the worst inputs, word loop, `8 ≤ n < 32`

`memcmp_cu_worst_wordk` (`k = 1..3`): for every `n` with `n / 8 = k`, the worst input of
`Memcmp/Worst.lean` (`k - 1` equal words, then a word that differs in its last byte,
`d = 8k - 1`) uses exactly `memcmpCost n = 77 + 55k` CUs. `k = 4` (`n = 32`), the
largest proof, is in `WorstWord4.lean`, to keep each module under about 3.5 GB. -/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

memcmp_worst memcmp_cu_worst_word1 "memcmp" 8 15 7 [0] [0, 1, 2, 3, 4, 5, 6, 7]
memcmp_worst memcmp_cu_worst_word2 "memcmp" 16 23 15 [0, 8] [8, 9, 10, 11, 12, 13, 14, 15]
memcmp_worst memcmp_cu_worst_word3 "memcmp" 24 31 23 [0, 8, 16] [16, 17, 18, 19, 20, 21, 22, 23]

end Builtins.Mem
