import Builtins.Mem.Memcmp.Cu

/-! # `bcmp`: the byte loop for `n = 1` takes 19 CUs

`bcmp_cu_byte1`: `memcmp_cu_byte1` (`Memcmp/Cu1.lean`) at `bcmp`'s entry, a module of its
own to keep each under about 3.5 GB. -/

namespace Builtins.Mem

open Sbpf

set_option maxHeartbeats 20000000 in
theorem bcmp_cu_byte1 :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCu1Spec := by
  memcmp_cu1_tac

end Builtins.Mem
