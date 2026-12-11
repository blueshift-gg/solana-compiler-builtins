import Builtins.Mem.Memcmp.Cu

/-! # `bcmp`: the exact cost of the straight-line paths

`bcmp_cu_straight`: `memcmp_cu_straight` (`Memcmp/Cu.lean`) at `bcmp`'s entry, a module of
its own to keep each under about 3.5 GB. -/

namespace Builtins.Mem

open Sbpf

set_option maxHeartbeats 20000000 in
theorem bcmp_cu_straight :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "bcmp").getD 0) memcmpCuSpec := by
  memcmp_cu_tac ((Builtins.Generated.entry "bcmp").getD 0)

end Builtins.Mem
