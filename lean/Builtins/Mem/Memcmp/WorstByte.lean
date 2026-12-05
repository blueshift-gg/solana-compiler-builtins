import Builtins.Mem.Memcmp.Worst

/-! # `memcmp`: exact cost of the worst inputs, byte loop

`memcmp_cu_worst_byten` (`n = 1..7`): the worst input of `Memcmp/Worst.lean` (equal bytes,
then a difference in the last one, `d = n - 1`) uses exactly `memcmpCost n = 10 + 9n`
CUs. The word loop is never reached (`n < 8`), so its case list is empty. -/

namespace Builtins.Mem

open Sbpf

-- One heavy proof at a time (not elaborated in parallel), to bound the memory.
set_option Elab.async false

memcmp_worst memcmp_cu_worst_byte1 "memcmp" 1 1 0 [] [0]
memcmp_worst memcmp_cu_worst_byte2 "memcmp" 2 2 1 [] [0, 1]
memcmp_worst memcmp_cu_worst_byte3 "memcmp" 3 3 2 [] [0, 1, 2]
memcmp_worst memcmp_cu_worst_byte4 "memcmp" 4 4 3 [] [0, 1, 2, 3]
memcmp_worst memcmp_cu_worst_byte5 "memcmp" 5 5 4 [] [0, 1, 2, 3, 4]
memcmp_worst memcmp_cu_worst_byte6 "memcmp" 6 6 5 [] [0, 1, 2, 3, 4, 5]
memcmp_worst memcmp_cu_worst_byte7 "memcmp" 7 7 6 [] [0, 1, 2, 3, 4, 5, 6]

end Builtins.Mem
