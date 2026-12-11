import Builtins.Generated.Code.Powidf2
import Builtins.Generated.Code.Muldf3
import Builtins.Generated.Code.Divdf3
import Builtins.Contains

/-!
# `__powidf2`: its local program

`__powidf2` calls `__muldf3` (slots 19, 29, 37, 51, 61 and 69 of its code) and `__divdf3`
(slot 76). Its proofs run on its local program `powidf2Q`: its code from slot 0, `__muldf3`'s
after it (slot 80), then `__divdf3`'s (slot 358), each call set to reach its callee
(`Code.local`). `powidf2_layoutOk` decides once that the local program keeps to its pieces and
that its only calls are those seven; `powidf2_link` then moves a run of it to any program
that holds the three codes, with each call reaching its callee there (`CallsTo`,
`Link.of_layout`).
-/

namespace Builtins.Float

open Sbpf

/-- The local program of `__powidf2`: its code, then `__muldf3`'s, then `__divdf3`'s. -/
abbrev powidf2Q : Program :=
  Code.local Generated.Code.powidf2 [Generated.Code.muldf3, Generated.Code.divdf3]
    [(19, 0), (29, 0), (37, 0), (51, 0), (61, 0), (69, 0), (76, 1)]

/-- The call sites of `__powidf2` that call `__muldf3` (the one at slot 76 calls `__divdf3`). -/
def powidf2MulSites : List Nat := [19, 29, 37, 51, 61, 69]

/-- The code each piece of `powidf2Q` holds, by its first slot. -/
def powidf2Code (x : Piece) : Code :=
  if x.qs = 0 then Generated.Code.powidf2
  else if x.qs = 80 then Generated.Code.muldf3 else Generated.Code.divdf3

/-- The internal calls of `powidf2Q`: `(slot, the start of the callee)`. -/
def powidf2Sites : List (Nat × Nat) :=
  [(19, 80), (29, 80), (37, 80), (51, 80), (61, 80), (69, 80), (76, 358)]

/-- The pieces of `powidf2Q` (`__powidf2`, `__muldf3`, `__divdf3`), at `e`, `em`, `ed` in a
program that holds them. -/
def powidf2Pieces (e em ed : Nat) : List (Piece × Nat) :=
  [(⟨0, 80⟩, e), (⟨80, 278⟩, em), (⟨358, 250⟩, ed)]

/-- The local program keeps to its pieces, matches the three codes, and its only calls are
`powidf2Sites`. -/
theorem powidf2_layoutOk :
    layoutOk (decode powidf2Q.text) (fun x => decode (powidf2Code x).text)
      (fun x => (powidf2Code x).len) [⟨0, 80⟩, ⟨80, 278⟩, ⟨358, 250⟩] powidf2Sites = true := by
  simp only [TextView.decode_fun]
  set_option maxRecDepth 100000 in decide +kernel

/-- The local program holds `__muldf3`'s code after `__powidf2`'s. -/
theorem powidf2Q_muldf3 : Contains powidf2Q 80 Generated.Code.muldf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- The local program holds `__divdf3`'s code after `__muldf3`'s. -/
theorem powidf2Q_divdf3 : Contains powidf2Q 358 Generated.Code.divdf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `__powidf2` at `e`, `__muldf3` at `em` and `__divdf3` at `ed`, whose
calls at `e + k` reach `em` (`k ∈ powidf2MulSites`) and at `e + 76` reach `ed`, runs the local
program's pieces the same way. -/
theorem powidf2_link {p : Program} {e em ed : Nat} (h : Contains p e Generated.Code.powidf2)
    (hm : Contains p em Generated.Code.muldf3) (hd : Contains p ed Generated.Code.divdf3)
    (hcm : ∀ k ∈ powidf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 76) ed) :
    Link powidf2Q p (powidf2Pieces e em ed) := by
  refine Link.of_layout powidf2Code powidf2Sites powidf2_layoutOk ?_ ?_
  · intro x hx
    simp only [powidf2Pieces, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h
    · exact hm
    · exact hd
  · intro x hx y hy k _ hxy
    simp only [powidf2Pieces, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    simp only [powidf2Sites, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
    simp only [powidf2MulSites, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hcm
    obtain ⟨h19, h29, h37, h51, h61, h69⟩ := hcm
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp at hxy <;>
      first
      | (exfalso; omega)
      | (rcases hxy with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      | (subst hxy; exact hcd)

end Builtins.Float
