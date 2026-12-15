import Builtins.Generated.Code.Modti3
import Builtins.Generated.Code.Umodti3
import Builtins.Contains

/-!
# `__modti3`: its local program

`__modti3` calls `__umodti3` (slot 14 of its code). Its proofs run on its local program
`modti3Q`: its code from slot 0, `__umodti3`'s after it (slot 23), the call set to reach it
(`Code.local`). `modti3_calleeOk` decides once that the local program keeps to its pieces;
`modti3_link` then moves a run of it to any program that holds both codes, with the call at
`e + 14` reaching the second (`CallsTo`).
-/

namespace Builtins.Modti3

open Sbpf

/-- The local program of `__modti3`: its code, then `__umodti3`'s. -/
abbrev modti3Q : Program := Code.local Generated.Code.modti3 [Generated.Code.umodti3] [(14, 0)]

/-- The local program keeps to its pieces, and its only call is slot 14's, to `__umodti3`. -/
theorem modti3_calleeOk :
    CalleeOk modti3Q Generated.Code.modti3 Generated.Code.umodti3 [14] := by
  leaf_ok

/-- The local program holds `__umodti3`'s code after `__modti3`'s. -/
theorem modti3Q_umodti3 : Contains modti3Q Generated.Code.modti3.len Generated.Code.umodti3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `__modti3` at `e`, `__umodti3` at `e'` and whose call at `e + 14`
reaches `e'` runs the local program's pieces the same way. -/
theorem modti3_link {p : Program} {e e' : Nat} (h : Contains p e Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.umodti3) :
    Link modti3Q p (calleePieces Generated.Code.modti3 Generated.Code.umodti3 e e') :=
  Link.of_callee modti3_calleeOk h ha (by simpa using hc)

end Builtins.Modti3
