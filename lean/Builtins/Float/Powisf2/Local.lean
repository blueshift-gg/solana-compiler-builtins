import Builtins.Generated.Code.Powisf2
import Builtins.Generated.Code.Mulsf3
import Builtins.Generated.Code.Divsf3
import Builtins.Contains

/-!
# `__powisf2`: its local program

`__powisf2` calls `__mulsf3` (slots 16, 25, 33, 47, 57 and 65 of its code) and `__divsf3`
(slot 69). Its proofs run on its local program `powisf2Q`: its code from slot 0, `__mulsf3`'s
after it (slot 84), then `__divsf3`'s (slot 245), each call set to reach its callee
(`Code.local`). `powisf2_layoutOk` decides once that the local program keeps to its pieces and
calls only those; `powisf2_link` (`Link.of_layout`) then moves a run of it to any program that
holds the three codes, with each call reaching its callee there (`CallsTo`).
-/

namespace Builtins.Float

open Sbpf

/-- The call sites of `__mulsf3` in `__powisf2`'s code. -/
def powisf2MulSites : List Nat := [16, 25, 33, 47, 57, 65]

/-- The local program of `__powisf2`: its code, then `__mulsf3`'s, then `__divsf3`'s. -/
abbrev powisf2Q : Program :=
  Code.local Generated.Code.powisf2 [Generated.Code.mulsf3, Generated.Code.divsf3]
    (powisf2MulSites.map (·, 0) ++ [(69, 1)])

/-- The pieces of `powisf2Q` (its code, `__mulsf3`'s, `__divsf3`'s), at `e`, `em` and `ed` in
another program. -/
def powisf2Pieces (e em ed : Nat) : List (Piece × Nat) :=
  [(⟨0, Generated.Code.powisf2.len⟩, e),
    (⟨Generated.Code.powisf2.len, Generated.Code.mulsf3.len⟩, em),
    (⟨Generated.Code.powisf2.len + Generated.Code.mulsf3.len, Generated.Code.divsf3.len⟩, ed)]

/-- The code each piece of `powisf2Q` holds. -/
def powisf2CodeOf (x : Piece) : Code :=
  if x.qs = 0 then Generated.Code.powisf2
  else if x.qs = Generated.Code.powisf2.len then Generated.Code.mulsf3
  else Generated.Code.divsf3

/-- Each internal call of `powisf2Q` (its slot, the start of the piece it calls). -/
def powisf2Sites : List (Nat × Nat) :=
  powisf2MulSites.map (·, Generated.Code.powisf2.len) ++
    [(69, Generated.Code.powisf2.len + Generated.Code.mulsf3.len)]

/-- The local program keeps to its pieces, and its calls are the seven above. -/
theorem powisf2_layoutOk :
    layoutOk (decode powisf2Q.text) (fun x => decode (powisf2CodeOf x).text)
      (fun x => (powisf2CodeOf x).len) ((powisf2Pieces 0 0 0).map Prod.fst) powisf2Sites =
      true := by
  leaf_ok

/-- The local program holds `__mulsf3`'s code after `__powisf2`'s. -/
theorem powisf2Q_mulsf3 :
    Contains powisf2Q Generated.Code.powisf2.len Generated.Code.mulsf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- The local program holds `__divsf3`'s code after `__mulsf3`'s. -/
theorem powisf2Q_divsf3 :
    Contains powisf2Q (Generated.Code.powisf2.len + Generated.Code.mulsf3.len)
      Generated.Code.divsf3 :=
  contains_of_view _ _ _ (by decide +kernel)

/-- A program that holds `__powisf2` at `e`, `__mulsf3` at `em` and `__divsf3` at `ed`, whose
calls at `e + 16`, …, `e + 65` reach `em` and at `e + 69` reaches `ed`, runs the local
program's pieces the same way. -/
theorem powisf2_link {p : Program} {e em ed : Nat} (h : Contains p e Generated.Code.powisf2)
    (hm : Contains p em Generated.Code.mulsf3) (hd : Contains p ed Generated.Code.divsf3)
    (hcm : ∀ k ∈ powisf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 69) ed) :
    Link powisf2Q p (powisf2Pieces e em ed) := by
  have l1 : Generated.Code.powisf2.len = 84 := rfl
  have l2 : Generated.Code.mulsf3.len = 161 := rfl
  refine Link.of_layout powisf2CodeOf powisf2Sites powisf2_layoutOk ?_ ?_
  · intro x hx
    simp only [powisf2Pieces, l1, l2, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simpa [powisf2CodeOf, l1, l2]
  · intro x hx y hy k hk hs
    simp only [powisf2Pieces, l1, l2, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    simp only [powisf2Sites, powisf2MulSites, l1, l2, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hs
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [Nat.zero_add] at hs ⊢ <;> (try omega)
    · exact hcm k (by simp only [powisf2MulSites, List.mem_cons, List.not_mem_nil]; omega)
    · obtain rfl : k = 69 := by omega
      exact hcd

end Builtins.Float
