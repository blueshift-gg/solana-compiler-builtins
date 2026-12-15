import Builtins.Witness
import Builtins.Float.Subsf3.Local

/-!
# `__subsf3`: the worst-case input, run concretely

`subsf3Spec`'s bound, 90, is `__addsf3`'s tight 87 plus the 3 instructions of `__subsf3`
(`xor64`, `call`, `exit`). Its worst input is `__addsf3`'s
(`Builtins/Float/Addsf3/Worst.lean`) with `b` negated: `a = 0x01000000`,
`b = 0x00ffffff`. `faults_local` shows that, given 89 CUs, it runs out of them before it returns,
so `subsf3_not_cu89` (in `Builtins/Float/Subsf3.lean`) refutes every bound below 90
(`Satisfies.refute_fault`).

As for `__subdf3` (`Builtins/Float/Subdf3/Worst.lean`), the kernel runs the model in the local
program `subsf3Q` (`Subsf3/Local.lean`: `__subsf3`'s code, then `__addsf3`'s), split at the
`call` (`runDepth_step`): the `xor64` by evaluation (`step_eq_stepV`), the `call` by
`step_call` with its `inProgram` from `size_ofChunks` (`inProgram_of_le`), then the rest
(`__addsf3` and the `exit`) in the kernel. `faults_at` moves the run to any program that holds
the two codes (`runRet_reloc`).
-/

open Sbpf

namespace Builtins.Float.Subsf3.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x01000000#64 0x00ffffff#64 0 0

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV subsf3Q (TextView.size subsf3Q.text) (TextView.byte subsf3Q.text) s

/-- After the `xor64`. -/
def s1 : State := (stepT (witnessAt 0 89)).nextD (witnessAt 0 89)

/-- The `call` at `s1`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size subsf3Q.text) (TextView.byte subsf3Q.text) s1.pc).getD default

set_option maxRecDepth 100000 in
theorem step1 : step subsf3Q (witnessAt 0 89) = .next s1 := by
  rw [step_eq_stepV]; rfl

section Call

set_option maxRecDepth 100000

theorem call_dec : decode subsf3Q.text s1.pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : (((s1.pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    8 * Code.localLen Builtins.Generated.Code.subsf3 [Builtins.Generated.Code.addsf3] := by
  decide +kernel

theorem call_in : inProgram subsf3Q ((s1.pc : Int) + 1 + callInsn.1.imm.toInt).toNat = true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : s1.cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ (s1.pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : s1.frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem step2 : step subsf3Q s1 =
    .next (enterState s1 ((s1.pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- With 89 CUs the worst input runs out before it returns (the local program). -/
theorem faults_local : (runRet subsf3Q 300 (witnessAt 0 89)).faultOf = some .cuExceeded := by
  rw [runRet, show (witnessAt 0 89).frames.length = 1 from rfl,
    runDepth_step (n := 299) step1 (by decide +kernel),
    runDepth_step (n := 298) step2 (by decide +kernel), runDepth_eq_runDepthV]
  decide +kernel

/-- With 89 CUs the worst input runs out before it returns, in any program that holds the
two codes. -/
theorem faults_at (p : Program) (e e' : Nat) (h : Contains p e Builtins.Generated.Code.subsf3)
    (hc : CallsTo p (e + 1) e') (ha : Contains p e' Builtins.Generated.Code.addsf3) :
    (runRet p 300 (witnessAt e 89)).isFault = true := by
  have := runRet_reloc (x := (⟨0, Builtins.Generated.Code.subsf3.len⟩, e)) (subsf3_link h hc ha)
    (by simp [calleePieces]) (s := witnessAt 0 89) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault faults_local) trivial
  rw [show witnessAt e 89 = { witnessAt 0 89 with pc := e } from rfl, this]
  rfl

end Builtins.Float.Subsf3.Worst
