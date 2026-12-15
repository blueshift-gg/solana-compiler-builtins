import Sbpf.Triple
import Sbpf.Vcgen
import Builtins.Witness
import Builtins.Float.Fma.Annot
import Builtins.Float.Fma.Spec

/-!
# `fma`: the worst input, run in the kernel

`fma_faults_local`: `x = 0x1f625a23d31fa3df`, `y = 0x1f606d9d380627e1`,
`z = 0x800000012d7de3bf` runs out of 248 CUs before it returns. The product's significands
`m_x·m_y` are `m_z·2^72 - 1` (`m_x·m_y ≡ -1 mod 2^72`), and the exponents put `z`'s last bit
`2^72` above the product's: `z` is subnormal (the special-operand path and the unpacking), the
product is shifted right by 19 into the low word, and the difference cancels to its last bit
(`1`: the negation, the shift by 62 into the top word, the shifts by 32, 16, 8, 4, 2, 1) and
rounds as a subnormal (to `-0`): every step of the longest path, 249 CUs.

The kernel runs the model on the code alone (`Builtins.Generated.Code.fma.prog`, from slot 0;
`runDepth_eq_runDepthV`, `decide +kernel`) in one go: its text is one small chunk, so the run
stays well within the memory cap. `fma_faults_at` moves it to any program that holds the code
(`runRet_at_leaf`).
-/

namespace Builtins.Float

open Sbpf Builtins.Float.Fma

/-- The worst input at slot `e`, with `cu` CUs. -/
def fmaWorstAt (e cu : Nat) : State :=
  argState e cu 0x1f625a23d31fa3df#64 0x1f606d9d380627e1#64 0x800000012d7de3bf#64 0

/-- With 248 CUs the worst input runs out before it returns (the code alone, from slot 0). -/
theorem fma_faults_local :
    (runRet Builtins.Generated.Code.fma.prog 400 (fmaWorstAt 0 248)).faultOf =
      some .cuExceeded := by
  rw [runRet, runDepth_eq_runDepthV]; decide +kernel

/-- With 248 CUs the worst input runs out before it returns, wherever a program holds the
code. -/
theorem fma_faults_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.fma) :
    (runRet p 400
      (argState e 248 0x1f625a23d31fa3df#64 0x1f606d9d380627e1#64
        0x800000012d7de3bf#64 0)).isFault = true :=
  runRet_at_leaf (s := fmaWorstAt 0 248) fma_leaf h rfl (argState_frames _ _ _ _ _ _) rfl
    fma_faults_local trivial

end Builtins.Float
