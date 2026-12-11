import Builtins.Generated.Code.Subdf3
import Builtins.Generated.Code.Adddf3
import Builtins.Contains

/-!
# `__subdf3`: its local program

`__subdf3` calls `__adddf3` (slot 3 of its code). Its proofs run on its local program
`subdf3Q`: its code from slot 0, `__adddf3`'s after it (slot 5), the call set to reach it
(`Code.local`). `subdf3_calleeOk` decides once that the local program keeps to its pieces;
`subdf3_link` then moves a run of it to any program that holds both codes, with the call at
`e + 3` reaching the second (`CallsTo`).
-/

namespace Builtins.Float

open Sbpf

/-- The local program of `__subdf3`: its code, then `__adddf3`'s. -/
abbrev subdf3Q : Program := Code.local Generated.Code.subdf3 [Generated.Code.adddf3] [(3, 0)]

/-- The local program keeps to its pieces, and its only call is slot 3's, to `__adddf3`. -/
theorem subdf3_calleeOk : CalleeOk subdf3Q Generated.Code.subdf3 Generated.Code.adddf3 [3] := by
  leaf_ok

/-- The local program holds `__adddf3`'s code after `__subdf3`'s. -/
theorem subdf3Q_adddf3 :
    Contains subdf3Q Generated.Code.subdf3.len Generated.Code.adddf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `__subdf3` at `e`, `__adddf3` at `e'` and whose call at `e + 3`
reaches `e'` runs the local program's pieces the same way. -/
theorem subdf3_link {p : Program} {e e' : Nat} (h : Contains p e Generated.Code.subdf3)
    (hc : CallsTo p (e + 3) e') (ha : Contains p e' Generated.Code.adddf3) :
    Link subdf3Q p (calleePieces Generated.Code.subdf3 Generated.Code.adddf3 e e') :=
  Link.of_callee subdf3_calleeOk h ha (by simpa using hc)

end Builtins.Float
