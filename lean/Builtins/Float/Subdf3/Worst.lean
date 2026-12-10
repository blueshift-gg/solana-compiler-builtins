import Builtins.Generated.Entries
import Builtins.NoVacuity

/-!
# `__subdf3`: the worst-case input, run concretely

`subdf3Spec`'s bound, 240, is `__adddf3`'s tight 236 plus the 4 instructions of
`__subdf3` (`lddw`, `xor64`, `call`, `exit`). Its worst input is `__adddf3`'s
(`Builtins/Float/Adddf3/Worst.lean`) with `b` negated: `a = 0x0008000000000001`,
`b = 0x0004000000000000` (both subnormal). `faults` shows that, given 239 CUs, it runs
out of them before it returns, so `subdf3_not_cu239` (in `Builtins/Float/Subdf3.lean`)
refutes every bound below 240 (`Satisfies.refute_fault`).

The kernel runs the model on it (`runDepth_eq_runDepthV`, `decide +kernel`), but not
through the `call`: its `inProgram` check reads the size of the whole text, which the
kernel would build byte by byte. So the run is split there (`runDepth_step`): the
`lddw` and the `xor64` by evaluation (`step_eq_stepV`), the `call` by `step_call` with its
`inProgram` from `size_ofChunks` (`inProgram_of_le`), then the rest (`__adddf3` and the
`exit`) in the kernel.
-/

open Sbpf

namespace Builtins.Float.Subdf3.Worst

/-- The worst-case input as a concrete call entry with `cu` CUs. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "subdf3").getD 0) cu
    0x0008000000000001#64 0x0004000000000000#64 0 0

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV Builtins.Generated.program (TextView.size Builtins.Generated.program.text)
    (TextView.byte Builtins.Generated.program.text) s

/-- After the `lddw` and after the `xor64`. -/
def s1 : State := (stepT (witness 239)).nextD (witness 239)
def s2 : State := (stepT s1).nextD s1

/-- The `call` at `s2`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size Builtins.Generated.program.text)
    (TextView.byte Builtins.Generated.program.text) s2.pc).getD default

set_option maxRecDepth 100000 in
theorem step1 : step Builtins.Generated.program (witness 239) = .next s1 := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step2 : step Builtins.Generated.program s1 = .next s2 := by
  rw [step_eq_stepV]; rfl

section Call

set_option maxRecDepth 100000

theorem call_dec :
    decode Builtins.Generated.program.text s2.pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : (((s2.pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    Builtins.Generated.textSize := by
  decide +kernel

theorem call_in :
    inProgram Builtins.Generated.program ((s2.pc : Int) + 1 + callInsn.1.imm.toInt).toNat =
      true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : s2.cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ (s2.pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : s2.frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem step3 : step Builtins.Generated.program s2 =
    .next (enterState s2 ((s2.pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- With 239 CUs the worst input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 239)).isFault = true := by
  rw [runRet, show (witness 239).frames.length = 1 from rfl,
    runDepth_step (n := 299) step1 (by decide +kernel),
    runDepth_step (n := 298) step2 (by decide +kernel),
    runDepth_step (n := 297) step3 (by decide +kernel), runDepth_eq_runDepthV]
  decide +kernel

end Builtins.Float.Subdf3.Worst
