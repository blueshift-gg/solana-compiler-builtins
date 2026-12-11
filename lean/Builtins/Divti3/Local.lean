import Builtins.Generated.Code.Divti3
import Builtins.Generated.Code.Udivti3
import Builtins.Contains

/-!
# `__divti3`: its local program

`__divti3` calls `__udivti3` (slot 14 of its code). Its proofs run on its local program
`divti3Q`: its code from slot 0, `__udivti3`'s after it (slot 24), the call set to reach it
(`Code.local`). `divti3_calleeOk` decides once that the local program keeps to its pieces;
`divti3_link` then moves a run of it to any program that holds both codes, with the call at
`e + 14` reaching the second (`CallsTo`).
-/

namespace Builtins.Divti3

open Sbpf

/-- The local program of `__divti3`: its code, then `__udivti3`'s. -/
abbrev divti3Q : Program := Code.local Generated.Code.divti3 [Generated.Code.udivti3] [(14, 0)]

/-- The local program keeps to its pieces, and its only call is slot 14's, to `__udivti3`. -/
theorem divti3_calleeOk :
    CalleeOk divti3Q Generated.Code.divti3 Generated.Code.udivti3 [14] := by
  leaf_ok

/-- The local program holds `__udivti3`'s code after `__divti3`'s. -/
theorem divti3Q_udivti3 : Contains divti3Q Generated.Code.divti3.len Generated.Code.udivti3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `__divti3` at `e`, `__udivti3` at `e'` and whose call at `e + 14`
reaches `e'` runs the local program's pieces the same way. -/
theorem divti3_link {p : Program} {e e' : Nat} (h : Contains p e Generated.Code.divti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.udivti3) :
    Link divti3Q p (calleePieces Generated.Code.divti3 Generated.Code.udivti3 e e') :=
  Link.of_callee divti3_calleeOk h ha (by simpa using hc)

end Builtins.Divti3
