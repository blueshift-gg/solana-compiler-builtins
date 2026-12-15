import Builtins.Generated.Code.Fdim
import Builtins.Generated.Code.Adddf3
import Builtins.Contains

/-!
# `fdim`: its local program

`fdim` calls `__adddf3` (slot 21 of its code). Its proofs run on its local program `fdimQ`:
its code from slot 0, `__adddf3`'s after it (slot 23), the call set to reach it
(`Code.local`). `fdim_calleeOk` decides once that the local program keeps to its pieces;
`fdim_link` then moves a run of it to any program that holds both codes, with the call at
`e + 21` reaching the second (`CallsTo`).
-/

namespace Builtins.Float

open Sbpf

/-- The local program of `fdim`: its code, then `__adddf3`'s. -/
abbrev fdimQ : Program := Code.local Generated.Code.fdim [Generated.Code.adddf3] [(21, 0)]

/-- The local program keeps to its pieces, and its only call is slot 21's, to `__adddf3`. -/
theorem fdim_calleeOk : CalleeOk fdimQ Generated.Code.fdim Generated.Code.adddf3 [21] := by
  leaf_ok

/-- The local program holds `__adddf3`'s code after `fdim`'s. -/
theorem fdimQ_adddf3 : Contains fdimQ Generated.Code.fdim.len Generated.Code.adddf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `fdim` at `e`, `__adddf3` at `e'` and whose call at `e + 21` reaches
`e'` runs the local program's pieces the same way. -/
theorem fdim_link {p : Program} {e e' : Nat} (h : Contains p e Generated.Code.fdim)
    (hc : CallsTo p (e + 21) e') (ha : Contains p e' Generated.Code.adddf3) :
    Link fdimQ p (calleePieces Generated.Code.fdim Generated.Code.adddf3 e e') :=
  Link.of_callee fdim_calleeOk h ha (by simpa using hc)

end Builtins.Float
