import Builtins.Witness
import Builtins.Float.Subdf3.Local

/-!
# `__subdf3`: the worst-case input, run concretely

`subdf3Spec`'s bound, 240, is `__adddf3`'s tight 236 plus the 4 instructions of
`__subdf3` (`lddw`, `xor64`, `call`, `exit`). Its worst input is `__adddf3`'s
(`Builtins/Float/Adddf3/Worst.lean`) with `b` negated: `a = 0x0008000000000001`,
`b = 0x0004000000000000` (both subnormal). `faults_local` shows that, given 239 CUs, it runs
out of them before it returns, so `subdf3_not_cu239` (in `Builtins/Float/Subdf3.lean`)
refutes every bound below 240 (`Satisfies.refute_fault`).

The kernel runs the model on it in the local program `subdf3Q` (`Subdf3/Local.lean`:
`__subdf3`'s code, then `__adddf3`'s; `runDepth_eq_runDepthV`, `decide +kernel`), but not
through the `call`: its `inProgram` check reads the size of the text, which the kernel would
build byte by byte. So the run is split there (`runDepth_step`): the `lddw` and the `xor64`
by evaluation (`step_eq_stepV`), the `call` by `step_call` with its `inProgram` from
`size_ofChunks` (`inProgram_of_le`), then the rest (`__adddf3` and the `exit`) in the
kernel. `faults_at` moves the run to any program that holds the two codes
(`runRet_reloc`).
-/

open Sbpf

namespace Builtins.Float.Subdf3.Worst

/-- The worst-case input as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x0008000000000001#64 0x0004000000000000#64 0 0

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV subdf3Q (TextView.size subdf3Q.text) (TextView.byte subdf3Q.text) s

/-- After the `lddw` and after the `xor64`. -/
def s1 : State := (stepT (witnessAt 0 239)).nextD (witnessAt 0 239)
def s2 : State := (stepT s1).nextD s1

/-- The `call` at `s2`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size subdf3Q.text) (TextView.byte subdf3Q.text) s2.pc).getD default

set_option maxRecDepth 100000 in
theorem step1 : step subdf3Q (witnessAt 0 239) = .next s1 := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step2 : step subdf3Q s1 = .next s2 := by
  rw [step_eq_stepV]; rfl

section Call

set_option maxRecDepth 100000

theorem call_dec : decode subdf3Q.text s2.pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : (((s2.pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    8 * Code.localLen Builtins.Generated.Code.subdf3 [Builtins.Generated.Code.adddf3] := by
  decide +kernel

theorem call_in : inProgram subdf3Q ((s2.pc : Int) + 1 + callInsn.1.imm.toInt).toNat = true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : s2.cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ (s2.pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : s2.frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem step3 : step subdf3Q s2 =
    .next (enterState s2 ((s2.pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- With 239 CUs the worst input runs out before it returns (the local program). -/
theorem faults_local : (runRet subdf3Q 300 (witnessAt 0 239)).faultOf = some .cuExceeded := by
  rw [runRet, show (witnessAt 0 239).frames.length = 1 from rfl,
    runDepth_step (n := 299) step1 (by decide +kernel),
    runDepth_step (n := 298) step2 (by decide +kernel),
    runDepth_step (n := 297) step3 (by decide +kernel), runDepth_eq_runDepthV]
  decide +kernel

/-- With 239 CUs the worst input runs out before it returns, in any program that holds the
two codes. -/
theorem faults_at (p : Program) (e e' : Nat) (h : Contains p e Builtins.Generated.Code.subdf3)
    (hc : CallsTo p (e + 3) e') (ha : Contains p e' Builtins.Generated.Code.adddf3) :
    (runRet p 300 (witnessAt e 239)).isFault = true := by
  have := runRet_reloc (x := (⟨0, Builtins.Generated.Code.subdf3.len⟩, e)) (subdf3_link h hc ha)
    (by simp [calleePieces]) (s := witnessAt 0 239) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault faults_local) trivial
  rw [show witnessAt e 239 = { witnessAt 0 239 with pc := e } from rfl, this]
  rfl

end Builtins.Float.Subdf3.Worst
