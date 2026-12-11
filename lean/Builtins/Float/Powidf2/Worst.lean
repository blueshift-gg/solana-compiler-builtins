import Builtins.Witness
import Builtins.Float.Powidf2.Local

/-!
# `__powidf2`: an input that reaches the bound, run concretely

`powidf2Spec`'s bound at `a = 0x0000000000000001` (the least subnormal), `b = 1` is `18`
(`powidf2Cost_one`): the entry to the parity test (`15`), and the return of `a` itself
(`3`: `m > n`, `r0 = r7`, `exit`), with no call. `faults_local` shows that, given `17` CUs,
it runs out before it returns, so `powidf2_not_cu` (in `Builtins/Float/Powidf2.lean`)
refutes the bound function minus one. (Every input uses exactly its bound,
`powidf2_cu_exact`, so any input would do; this one takes no call.)

The kernel runs the model in the local program `powidf2Q` (`Powidf2/Local.lean`;
`runDepth_eq_runDepthV`, `decide +kernel`); `faults_at` moves the run to any program that
holds the three codes (`runRet_reloc`).
-/

open Sbpf

namespace Builtins.Float.Powidf2.Worst

/-- The input `a = 0x1`, `b = 1` as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x0000000000000001#64 1#64 0 0

/-- With 17 CUs the input runs out before it returns (the local program). -/
theorem faults_local : (runRet powidf2Q 300 (witnessAt 0 17)).faultOf = some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 17 CUs the input runs out before it returns, in any program that holds the three
codes. -/
theorem faults_at (p : Program) (e em ed : Nat) (h : Contains p e Builtins.Generated.Code.powidf2)
    (hm : Contains p em Builtins.Generated.Code.muldf3)
    (hd : Contains p ed Builtins.Generated.Code.divdf3)
    (hcm : ∀ k ∈ powidf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 76) ed) :
    (runRet p 300 (witnessAt e 17)).isFault = true := by
  have := runRet_reloc (x := (⟨0, 80⟩, e)) (powidf2_link h hm hd hcm hcd)
    (by simp [powidf2Pieces]) (s := witnessAt 0 17) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault faults_local) trivial
  rw [show witnessAt e 17 = { witnessAt 0 17 with pc := e } from rfl, this]
  rfl

end Builtins.Float.Powidf2.Worst
