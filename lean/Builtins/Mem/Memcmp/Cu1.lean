import Builtins.Mem.Memcmp.Cu

/-! # `memcmp`: the byte loop for `n = 1` takes 19 CUs

`memcmp_cu_byte1_local` (`memcmpCu1Spec`, `Memcmp/Cu.lean`; on the code alone, from slot 0), a
module of its own to keep each under about 3.5 GB, and `memcmp_cu_byte1_at`, wherever a
program holds the code. -/

namespace Builtins.Mem

open Sbpf

set_option maxHeartbeats 20000000 in
theorem memcmp_cu_byte1_local : Satisfies Generated.Code.memcmp.prog 0 memcmpCu1Spec := by
  memcmp_cu1_tac

theorem memcmp_cu_byte1_at (p : Program) (e : Nat) (h : Contains p e Generated.Code.memcmp) :
    Satisfies p e memcmpCu1Spec :=
  memcmp_cu_byte1_local.at_leaf memcmp_leaf h (by pc_free)

end Builtins.Mem
