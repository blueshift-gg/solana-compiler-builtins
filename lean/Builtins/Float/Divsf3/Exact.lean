import Builtins.Float.Divsf3.ExactEntry
import Builtins.Float.Divsf3.Exact29
import Builtins.Float.Divsf3.Exact81
import Builtins.Float.Divsf3.ExactObl

/-!
# `__divsf3`: the exact cost of every input (proved)

`divsf3_cu_exact_local` (anywhere a program holds the code: `divsf3_cu_exact_at`): the
bytecode of `__divsf3` returns `divsf3Impl a b` in `r0`, writes no
memory, and uses exactly `divsf3CostOf a b` CUs (`Builtins/Float/Divsf3/Cost.lean`), from an
entry with at least that many. The annotation (`Builtins/Float/Divsf3/ExactAnnot.lean`) has
`divsf3_impl`'s eight cut points, each invariant with the CU clause
`s.cu = s0.cu - cost + rest` (`rest` the cost of the invariant's stage on the live registers),
and the variant `DsRem`, the CUs left minus `s0.cu - cost`.

Each obligation (`Builtins/Float/Divsf3/{ExactEntry,Exact29,Exact81,ExactObl}.lean`) executes its paths with
`divsf_exec` (`vcgen_exec`'s `simp` after the obligation has named the CU clause `hcu`), closes
the CU goals with `divsfx_cu` (the stage's cost unfolded in `hcu`, its tests decided by the
path's, `divsf_cu_omega`), then clears the CU facts (`divsf_clear_cu`: the kernel would unfold
the cost functions in a proof that mentions them) and closes the result goals as
`divsf3_impl` does (`Builtins/Float/Divsf3/{OblEntry,Obl}.lean`). The entry's CU clause is
`divsf3CostOf`'s own unfolding.
-/

namespace Builtins.Float.Divsf3

open Sbpf

/-- The bytecode of `__divsf3` computes `divsf3Impl (r1) (r2)` in `r0` and uses exactly
`divsf3CostOf (r1) (r2)` CUs (its code alone, from slot 0). -/
theorem divsf3_cu_exact_local : Satisfies Builtins.Generated.Code.divsf3.prog 0 divsf3ExactSpec :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, annX]; decide) @dsx_vc_entry
    ⟨@dsx_vc_18, @dsx_vc_29, @dsx_vc_45, @dsx_vc_81, @dsx_vc_101, @dsx_vc_110, @dsx_vc_122, @dsx_vc_136⟩

/-- `divsf3_cu_exact_local`, wherever a program holds the code. -/
theorem divsf3_cu_exact_at (p : Program) (e : Nat)
    (h : Contains p e Builtins.Generated.Code.divsf3) : Satisfies p e divsf3ExactSpec :=
  divsf3_cu_exact_local.at_leaf divsf3_leaf h (by pc_free)

/-- The cost function on `__divsf3`'s worst input (84 CUs, `divsf3_not_cu83`) and on
`3 / 2` (a normal quotient, 28 CUs). -/
example : divsf3CostOf 0x104#64 0x38500000#64 = 84 := by decide +kernel
example : divsf3CostOf 0x40400000#64 0x40000000#64 = 28 := by decide +kernel

end Builtins.Float.Divsf3
