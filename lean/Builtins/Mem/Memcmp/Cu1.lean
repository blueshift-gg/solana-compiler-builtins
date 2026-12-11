import Builtins.Mem.Memcmp.Cu

/-! # `memcmp`: the byte loop for `n = 1` takes 19 CUs

`memcmp_cu_byte1` (`memcmpCu1Spec`, `Memcmp/Cu.lean`), a module of its own to keep each
under about 3.5 GB. -/

namespace Builtins.Mem

open Sbpf

set_option maxHeartbeats 20000000 in
theorem memcmp_cu_byte1 :
    Satisfies Builtins.Generated.program ((Builtins.Generated.entry "memcmp").getD 0) memcmpCu1Spec := by
  memcmp_cu1_tac

end Builtins.Mem
