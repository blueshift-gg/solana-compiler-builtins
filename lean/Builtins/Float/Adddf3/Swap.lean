import Builtins.Float.Adddf3.Layer1

/-!
# `__adddf3` with its operands swapped: 2 CUs less (proved)

`adddf3_impl_swap_local` (anywhere a program holds the code: `adddf3_impl_swap_at`): the
bytecode of `__adddf3` meets `adddf3SwapSpec`, which is
`adddf3ImplSpec` (the result is `adddf3Impl a b`, no memory written) with the bound 234
instead of 236 when `|a| < |b|` (the bits below the sign). Then the order test at
`e + 17` swaps the operands, and takes both of its jumps (3 CUs, against 5 when it does
not swap; `finiteCost`, `Builtins/Float/Adddf3/Cost.lean`), and the rest is bounded as
in `adddf3_impl`: `finiteCost_le_swap` (`Builtins/Float/Adddf3/CostBound.lean`).

It is the callee summary of `fdim` (`Builtins/Float/Fdim.lean`), whose path to its call
on two negative operands costs 2 CUs more than the other path, and always swaps.

The obligations of the cut points are `adddf3_impl`'s (`vc_17` … `vc_318`): a `CutVC`
does not read the spec's bound, only its `pre`, `post` and `writes`
(`cutVC_withBound`). Only the entry obligation is proved again (`vc_entry_swap`), against
the new bound.
-/

open Sbpf

namespace Builtins.Float.Adddf3

/-- `wpStep` does not read the spec's bound. -/
theorem wpStep_withBound (p : Program) (sp : Spec) (f : State → Nat) (a : Annot p)
    (s0 : State) (P n : Nat) (s : State) (acc : Nat) :
    wpStep p { sp with cuBound := f } a s0 P n s acc = wpStep p sp a s0 P n s acc := by
  induction n generalizing s acc with
  | zero => rfl
  | succ n ih =>
    rw [wpStep_succ, wpStep_succ]
    have : wpStep p { sp with cuBound := f } a s0 P n = wpStep p sp a s0 P n :=
      funext fun s => funext fun acc => ih s acc
    rw [this]
    rfl

/-- A cut point's obligation does not read the spec's bound: it holds for a spec with the
same `pre`, `post` and `writes`. -/
theorem cutVC_of_fields {p : Program} {e : Nat} {sp sp' : Spec} {a : Annot p} {j : Nat}
    (hpre : sp'.pre = sp.pre) (hpost : sp'.post = sp.post) (hw : sp'.writes = sp.writes)
    (h : CutVC p e sp a j) : CutVC p e sp' a j := by
  have hsp : sp' = { sp with cuBound := sp'.cuBound } := by
    cases sp; cases sp'; simp_all
  intro s0 hpre' hpc s hinv
  rw [hsp, wpStep_withBound]
  exact h s0 (hpre ▸ hpre') hpc s hinv

/-- `|a| < |b|`, the test of the swap at `e + 17`. -/
def swaps (a b : BitVec 64) : Bool := decide (a &&& absMask < b &&& absMask)

/-- `adddf3ImplSpec` with 2 CUs less when the operands are swapped. -/
def adddf3SwapSpec : Spec :=
  { adddf3ImplSpec with cuBound := fun s => if swaps (s.regs 1) (s.regs 2) then 234 else 236 }

set_option maxHeartbeats 800000 in
/-- The entry obligation against `adddf3SwapSpec`'s bound: `adddf3_impl`'s (`vc_entry`), with
the swapped path's cost bounded by `finiteCost_le_swap`. -/
theorem vc_entry_swap : EntryVC Builtins.Generated.Code.adddf3.prog e₀ adddf3SwapSpec (ann e₀) := by
  vc_goal [adddf3SwapSpec, adddf3ImplSpec, ann]
  add_exec_entry
  all_goals vcgen_destruct
  all_goals vsplit
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals inv_subst
  all_goals regs_subst
  all_goals first
    | done
    | decide
    | (exfalso; bv_omega)
    | (simp only [absMask, infRep] at *; bv_omega)
    | (refine Nat.le_trans (Nat.add_le_add_left (finiteCost_le_swap _ _ ?_ ?_ ?_) 14)
          (by decide) <;> (simp only [swaps, decide_eq_true_eq, infRep, absMask] at *; bv_omega))
    | (refine Nat.le_trans (Nat.add_le_add_left (finiteCost_le _ _ ?_ ?_) 14) (by decide) <;>
          (simp only [infRep, absMask] at *; bv_omega))
    | (simp only [adddf3Impl, signBit, absMask, infRep, quietBit, qnanRep] at *
       repeat' split
       all_goals first
         | (with_reducible rfl)
         | (exfalso; bv_omega)
         | exact BitVec.xor_comm _ _
         | exact BitVec.and_comm _ _
         | (exfalso; simp_all [BitVec.xor_comm]; done))

/-- `__adddf3` computes `adddf3Impl r1 r2` into `r0`, writes no memory, and takes at most
234 CUs if `|r1| < |r2|`, else 236. -/
theorem adddf3_impl_swap_local : Satisfies Builtins.Generated.Code.adddf3.prog 0 adddf3SwapSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry_swap
    ⟨@cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_17,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_22,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_87,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_142,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_150,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_165,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_196,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_252,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_278,
      @cutVC_of_fields _ _ adddf3ImplSpec adddf3SwapSpec _ _ rfl rfl rfl @vc_318⟩

/-- `adddf3_impl_swap_local`, wherever a program holds the code. -/
theorem adddf3_impl_swap_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.adddf3) : Satisfies p e adddf3SwapSpec :=
  adddf3_impl_swap_local.at_leaf adddf3_leaf h (by pc_free)

end Builtins.Float.Adddf3
