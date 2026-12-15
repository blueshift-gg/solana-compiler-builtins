import Builtins.Generated.Code.Subsf3
import Builtins.Generated.Code.Addsf3
import Builtins.Contains

/-!
# `__subsf3`: its local program

`__subsf3` calls `__addsf3` (slot 1 of its code). Its proofs run on its local program
`subsf3Q`: its code from slot 0, `__addsf3`'s after it (slot 3), the call set to reach it
(`Code.local`). `subsf3_calleeOk` decides once that the local program keeps to its pieces;
`subsf3_link` then moves a run of it to any program that holds both codes, with the call at
`e + 1` reaching the second (`CallsTo`).
-/

namespace Builtins.Float

open Sbpf

/-- The local program of `__subsf3`: its code, then `__addsf3`'s. -/
abbrev subsf3Q : Program := Code.local Generated.Code.subsf3 [Generated.Code.addsf3] [(1, 0)]

/-- The local program keeps to its pieces, and its only call is slot 1's, to `__addsf3`. -/
theorem subsf3_calleeOk : CalleeOk subsf3Q Generated.Code.subsf3 Generated.Code.addsf3 [1] := by
  leaf_ok

/-- The local program holds `__addsf3`'s code after `__subsf3`'s. -/
theorem subsf3Q_addsf3 :
    Contains subsf3Q Generated.Code.subsf3.len Generated.Code.addsf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `__subsf3` at `e`, `__addsf3` at `e'` and whose call at `e + 1`
reaches `e'` runs the local program's pieces the same way. -/
theorem subsf3_link {p : Program} {e e' : Nat} (h : Contains p e Generated.Code.subsf3)
    (hc : CallsTo p (e + 1) e') (ha : Contains p e' Generated.Code.addsf3) :
    Link subsf3Q p (calleePieces Generated.Code.subsf3 Generated.Code.addsf3 e e') :=
  Link.of_callee subsf3_calleeOk h ha (by simpa using hc)

end Builtins.Float
