import Builtins.Witness
import Builtins.RunSplit
import Builtins.Float.Powidf2.Local

/-!
# `__powidf2`: an input that reaches the bound, run concretely

`powidf2Spec`'s bound at `a = 0x0000000000000001` (the least subnormal), `b = 2` is `226`
(`powidf2Cost_two`): the entry and the trailing-zero loop's round (`27` instructions with the
`call`), the squaring at `__muldf3`'s `195` (its costliest path, `Muldf3/Worst.lean`: two
subnormal operands, flushed to `+0`), and the exit (`4`). `faults_local` shows that, given `225`
CUs, it runs out before it returns, so `powidf2_not_cu` (in `Builtins/Float/Powidf2.lean`)
refutes the bound function minus one.

As in `Fdim/Worst.lean`, the kernel runs the model in the local program `powidf2Q`
(`Powidf2/Local.lean`; `runDepth_eq_runDepthV`, `decide +kernel`) but not through the `call`,
whose `inProgram` check reads the size of the text: the instructions before it by evaluation (`step_eq_stepV`), the `call` by
`step_call` with its `inProgram` from `size_ofChunks` (`inProgram_of_le`), then the rest
(`__muldf3` and the exit) in the kernel, in two halves split 100 steps into `__muldf3`
(`mid`, `Builtins/RunSplit.lean`), so that each stays within the memory budget. `faults_at`
moves the run to any program that holds the three codes (`runRet_reloc`).
-/

open Sbpf

namespace Builtins.Float.Powidf2.Worst

/-- The input `a = 0x1`, `b = 2` as a concrete call entry at slot `e` with `cu` CUs. -/
def witnessAt (e cu : Nat) : State :=
  argState e cu 0x0000000000000001#64 2#64 0 0

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV powidf2Q (TextView.size powidf2Q.text)
    (TextView.byte powidf2Q.text) s

/-- The state after `k` steps from `witnessAt 0 225`. -/
def sAt : Nat → State
  | 0 => witnessAt 0 225
  | k + 1 => (stepT (sAt k)).nextD (sAt k)

set_option maxRecDepth 100000 in
theorem step0 : step powidf2Q (sAt 0) = .next (sAt 1) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step1 : step powidf2Q (sAt 1) = .next (sAt 2) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step2 : step powidf2Q (sAt 2) = .next (sAt 3) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step3 : step powidf2Q (sAt 3) = .next (sAt 4) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step4 : step powidf2Q (sAt 4) = .next (sAt 5) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step5 : step powidf2Q (sAt 5) = .next (sAt 6) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step6 : step powidf2Q (sAt 6) = .next (sAt 7) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step7 : step powidf2Q (sAt 7) = .next (sAt 8) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step8 : step powidf2Q (sAt 8) = .next (sAt 9) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step9 : step powidf2Q (sAt 9) = .next (sAt 10) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step10 : step powidf2Q (sAt 10) = .next (sAt 11) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step11 : step powidf2Q (sAt 11) = .next (sAt 12) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step12 : step powidf2Q (sAt 12) = .next (sAt 13) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step13 : step powidf2Q (sAt 13) = .next (sAt 14) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step14 : step powidf2Q (sAt 14) = .next (sAt 15) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step15 : step powidf2Q (sAt 15) = .next (sAt 16) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step16 : step powidf2Q (sAt 16) = .next (sAt 17) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step17 : step powidf2Q (sAt 17) = .next (sAt 18) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step18 : step powidf2Q (sAt 18) = .next (sAt 19) := by
  rw [step_eq_stepV]; rfl

set_option maxRecDepth 100000 in
theorem step19 : step powidf2Q (sAt 19) = .next (sAt 20) := by
  rw [step_eq_stepV]; rfl

/-- The `call` at `sAt 20`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size powidf2Q.text)
    (TextView.byte powidf2Q.text) (sAt 20).pc).getD default

section Call

set_option maxRecDepth 100000

theorem call_dec :
    decode powidf2Q.text (sAt 20).pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : ((((sAt 20).pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    8 * Code.localLen Builtins.Generated.Code.powidf2
      [Builtins.Generated.Code.muldf3, Builtins.Generated.Code.divdf3] := by
  decide +kernel

theorem call_in :
    inProgram powidf2Q (((sAt 20).pc : Int) + 1 + callInsn.1.imm.toInt).toNat =
      true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : (sAt 20).cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ ((sAt 20).pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : (sAt 20).frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem stepCall : step powidf2Q (sAt 20) =
    .next (enterState (sAt 20) (((sAt 20).pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- `__muldf3`'s entry, after the `call`. -/
def sEnter : State := enterState (sAt 20) (((sAt 20).pc : Int) + 1 + callInsn.1.imm.toInt).toNat

/-- `n` steps from `s` at depth 1, through the text's view. -/
abbrev runT (n : Nat) (s : State) : Step :=
  runDepthV powidf2Q (TextView.size powidf2Q.text)
    (TextView.byte powidf2Q.text) 1 n s

/-- The state 100 steps into `__muldf3`, where the kernel run is split
(`Builtins/RunSplit.lean`; `__muldf3` reads no memory). -/
def mid : State := (runT 100 sEnter).nextD sEnter

/-- `mid`'s registers, `pc`, CUs, regions and frames, literally. -/
def pin : RunSplit.Pin where
  regs := fun r => [0x0#64, 0x0#64, 0x1#64, 0x0#64, 0x1#64, 0x10000000000000#64, 0x0#64, 0xffffffffffffffcd#64, 0x10000000000000#64, 0x34#64, 0x200003000#64].getD r.val 0
  pc := 325
  cu := 104
  regions := (witnessAt 0 225).regions
  frames := [⟨22, fun i => [0x2#64, 0x1#64, 0x2#64, 0x0#64].getD i.val 0, 0x200002000#64⟩, ⟨0, fun i => [0x0#64, 0x0#64, 0x0#64, 0x0#64].getD i.val 0, 0x200001000#64⟩]
  memLo := 0x200002fc0#64
  bytes := []

set_option maxRecDepth 100000 in
theorem first_half : RunSplit.isNext (runT 100 sEnter) = true ∧ pin.Holds mid := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem second_half : (runT 179 (pin.apply mid)).faultOf = some .cuExceeded := by
  decide +kernel

/-- With 225 CUs the input runs out before it returns (the local program). -/
theorem faults_local : (runRet powidf2Q 300 (witnessAt 0 225)).faultOf = some .cuExceeded := by
  have h1 : runDepth powidf2Q 1 100 sEnter = .next mid := by
    rw [runDepth_eq_runDepthV]; exact RunSplit.eq_next sEnter first_half.1
  rw [runRet, show (witnessAt 0 225).frames.length = 1 from rfl, show witnessAt 0 225 = sAt 0 from rfl,
    runDepth_step (n := 299) step0 (by decide +kernel),
    runDepth_step (n := 298) step1 (by decide +kernel),
    runDepth_step (n := 297) step2 (by decide +kernel),
    runDepth_step (n := 296) step3 (by decide +kernel),
    runDepth_step (n := 295) step4 (by decide +kernel),
    runDepth_step (n := 294) step5 (by decide +kernel),
    runDepth_step (n := 293) step6 (by decide +kernel),
    runDepth_step (n := 292) step7 (by decide +kernel),
    runDepth_step (n := 291) step8 (by decide +kernel),
    runDepth_step (n := 290) step9 (by decide +kernel),
    runDepth_step (n := 289) step10 (by decide +kernel),
    runDepth_step (n := 288) step11 (by decide +kernel),
    runDepth_step (n := 287) step12 (by decide +kernel),
    runDepth_step (n := 286) step13 (by decide +kernel),
    runDepth_step (n := 285) step14 (by decide +kernel),
    runDepth_step (n := 284) step15 (by decide +kernel),
    runDepth_step (n := 283) step16 (by decide +kernel),
    runDepth_step (n := 282) step17 (by decide +kernel),
    runDepth_step (n := 281) step18 (by decide +kernel),
    runDepth_step (n := 280) step19 (by decide +kernel),
    runDepth_step (n := 279) stepCall (by decide +kernel),
    show enterState (sAt 20) (((sAt 20).pc : Int) + 1 + callInsn.1.imm.toInt).toNat = sEnter from rfl,
    show 279 = 100 + 179 from rfl, RunSplit.runDepth_add 100 h1,
    ← RunSplit.Pin.apply_eq first_half.2, runDepth_eq_runDepthV]
  exact second_half

/-- With 225 CUs the input runs out before it returns, in any program that holds the three
codes. -/
theorem faults_at (p : Program) (e em ed : Nat) (h : Contains p e Builtins.Generated.Code.powidf2)
    (hm : Contains p em Builtins.Generated.Code.muldf3)
    (hd : Contains p ed Builtins.Generated.Code.divdf3)
    (hcm : ∀ k ∈ powidf2MulSites, CallsTo p (e + k) em) (hcd : CallsTo p (e + 75) ed) :
    (runRet p 300 (witnessAt e 225)).isFault = true := by
  have := runRet_reloc (x := (⟨0, 93⟩, e)) (powidf2_link h hm hd hcm hcd)
    (by simp [powidf2Pieces]) (s := witnessAt 0 225) rfl (argState_frames _ _ _ _ _ _)
    (Step.eq_fault faults_local) trivial
  rw [show witnessAt e 225 = { witnessAt 0 225 with pc := e } from rfl, this]
  rfl

end Builtins.Float.Powidf2.Worst
