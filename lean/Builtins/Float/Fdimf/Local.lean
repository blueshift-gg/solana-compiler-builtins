import Builtins.Generated.Code.Fdimf
import Builtins.Generated.Code.Addsf3
import Builtins.Contains

/-!
# `fdimf`: its local program

`fdimf` calls `__addsf3` (slot 20 of its code). Its proofs run on its local program
`fdimfQ`: its code from slot 0, `__addsf3`'s after it (slot 22), the call set to reach it
(`Code.local`). `fdimf_calleeOk` decides once that the local program keeps to its pieces;
`fdimf_link` then moves a run of it to any program that holds both codes, with the call at
`e + 20` reaching the second (`CallsTo`).
-/

namespace Builtins.Float

open Sbpf

/-- The local program of `fdimf`: its code, then `__addsf3`'s. -/
abbrev fdimfQ : Program := Code.local Generated.Code.fdimf [Generated.Code.addsf3] [(20, 0)]

/-- The local program keeps to its pieces, and its only call is slot 20's, to `__addsf3`. -/
theorem fdimf_calleeOk : CalleeOk fdimfQ Generated.Code.fdimf Generated.Code.addsf3 [20] := by
  leaf_ok

/-- The local program holds `__addsf3`'s code after `fdimf`'s. -/
theorem fdimfQ_addsf3 :
    Contains fdimfQ Generated.Code.fdimf.len Generated.Code.addsf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `fdimf` at `e`, `__addsf3` at `e'` and whose call at `e + 20`
reaches `e'` runs the local program's pieces the same way. -/
theorem fdimf_link {p : Program} {e e' : Nat} (h : Contains p e Generated.Code.fdimf)
    (hc : CallsTo p (e + 20) e') (ha : Contains p e' Generated.Code.addsf3) :
    Link fdimfQ p (calleePieces Generated.Code.fdimf Generated.Code.addsf3 e e') :=
  Link.of_callee fdimf_calleeOk h ha (by simpa using hc)

end Builtins.Float
