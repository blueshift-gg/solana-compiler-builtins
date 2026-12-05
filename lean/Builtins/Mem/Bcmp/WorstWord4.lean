import Builtins.Mem.Memcmp.Worst

/-! # `bcmp`: exact cost of the worst input, word loop, `n = 32`

`bcmp_cu_worst_word4`: for `n = 32`, the worst input of `Memcmp/Worst.lean` (three equal
words, then a word that differs in its last byte, `d = 31`) uses exactly
`memcmpCost 32 = 297` CUs (`bcmp` has the same body at its own entry; see `Bcmp.lean`), the longest inline path. -/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

memcmp_worst bcmp_cu_worst_word4 "bcmp" 32 32 31 [0, 8, 16, 24] [24, 25, 26, 27, 28, 29, 30, 31]

end Builtins.Mem
