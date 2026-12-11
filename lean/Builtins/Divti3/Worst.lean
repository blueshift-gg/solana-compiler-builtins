import Builtins.Generated.Entries
import Builtins.NoVacuity
import Builtins.RunSplit

/-!
# `__divti3`: the costliest input, run concretely

`a = i128::MIN` (`-2^127`: negative with a zero low half, the costliest negation),
`b = 0x40242031_ec2ca713651d06ec`, positive, so the quotient is negated. `__udivti3` takes
its 64-bit quotient path on the magnitudes with `clz(d_hi) = 33` (which needs
`n_hi ≥ 2^63`, so of the magnitudes only `2^127`), one correction in its first digit loop
(the most `n_hi ≤ 2^63` allows, `kle1`), two in the second, and the costliest final
correction: 241 CUs, `Udivti3.specMag`'s bound. The wrapper's path costs 18. The run costs
259 CUs, the spec's bound; `faults` shows that, given 258, it runs out before it returns,
so `divti3_not_cu258` (in `Builtins/Divti3.lean`) refutes every bound below 259
(`Satisfies.refute_fault`).

The kernel runs the model on it (`runDepth_eq_runDepthV`, `decide +kernel`), but not through
the `call`: its `inProgram` check reads the size of the whole text, which the kernel would
build byte by byte (as for `__subdf3`, `Builtins/Float/Subdf3/Worst.lean`). So the run is
split there: the steps before it by evaluation (`runDepth_prefix`), the `call` by `step_call`
with its `inProgram` from `size_ofChunks` (`inProgram_of_le`), then the rest (`__udivti3` and
the sign fix-up) in the kernel, in two halves split 120 steps into the callee (`mid`,
`Builtins/RunSplit.lean`), so that each stays within the memory budget.

`runDepth_prefix` and `stepsT` are shared with `__modti3` (`Builtins/Modti3/Worst.lean`).
This module imports no proof, so that the run stays under the memory budget.
-/

open Sbpf

namespace Builtins.Divti3.Worst

/-- One step, through the text's view. -/
abbrev stepT (s : State) : Step :=
  stepV Builtins.Generated.program (TextView.size Builtins.Generated.program.text)
    (TextView.byte Builtins.Generated.program.text) s

/-- `k` steps from `s`, through the text's view. -/
def stepsT : Nat → State → State
  | 0, s => s
  | k + 1, s => (stepT (stepsT k s)).nextD (stepsT k s)

/-- The step continues. -/
def isNextB : Step → Bool
  | .next _ => true
  | _ => false

theorem step_of_isNext {s : State} (h : isNextB (stepT s) = true) :
    step Builtins.Generated.program s = .next ((stepT s).nextD s) := by
  rw [step_eq_stepV]
  show stepT s = _
  cases h' : stepT s with
  | next t => rfl
  | _ => simp [h', isNextB] at h

/-- The first `k` steps from `s` continue and stay in the run's frames (`d`): the run
continues from `stepsT k s`. -/
theorem runDepth_prefix (s : State) (d : Nat) :
    ∀ k n, (∀ i < k, isNextB (stepT (stepsT i s)) = true ∧
        d ≤ (stepsT (i + 1) s).frames.length) →
      runDepth Builtins.Generated.program d (n + k) s =
        runDepth Builtins.Generated.program d n (stepsT k s)
  | 0, n, _ => rfl
  | k + 1, n, h => by
    rw [show n + (k + 1) = (n + 1) + k by omega,
      runDepth_prefix s d k (n + 1) (fun i hi => h i (by omega))]
    have ⟨h1, h2⟩ := h k (by omega)
    exact runDepth_step (s' := stepsT (k + 1) s) (step_of_isNext h1) (by omega)

/-- The input as a concrete call entry with `cu` CUs. -/
def witness (cu : Nat) : State :=
  argState ((Builtins.Generated.entry "divti3").getD 0) cu
    0x0000000000000000#64 0x8000000000000000#64 0xec2ca713651d06ec#64 0x0000000040242031#64

/-- The steps before the `call` (`a < 0` with a zero low half, `b ≥ 0`). -/
abbrev pre : Nat := 9

/-- At the `call`. -/
def sc : State := stepsT pre (witness 258)

/-- The `call` at `sc`. -/
def callInsn : Insn × Nat :=
  (decodeV (TextView.size Builtins.Generated.program.text)
    (TextView.byte Builtins.Generated.program.text) sc.pc).getD default

section Call

set_option maxRecDepth 100000

theorem prefix_ok : ∀ i < pre, isNextB (stepT (stepsT i (witness 258))) = true ∧
    1 ≤ (stepsT (i + 1) (witness 258)).frames.length := by
  decide +kernel

theorem call_dec :
    decode Builtins.Generated.program.text sc.pc = some (callInsn.1, callInsn.2) := by
  rw [TextView.decode_eq]; rfl

theorem call_le : (((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat + 1) * 8 ≤
    Builtins.Generated.textSize := by
  decide +kernel

theorem call_in :
    inProgram Builtins.Generated.program ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat =
      true :=
  inProgram_of_le (size_ofChunks _ _ _) call_le

theorem call_cu : sc.cu ≠ 0 := by decide +kernel
theorem call_opc : callInsn.1.opc = 0x85 := by decide +kernel
theorem call_src : callInsn.1.src = 1 := by decide +kernel
theorem call_t : (0 : Int) ≤ (sc.pc : Int) + 1 + callInsn.1.imm.toInt := by decide +kernel
theorem call_depth : sc.frames.length + 1 ≠ maxCallDepth := by decide +kernel

theorem step_call' : step Builtins.Generated.program sc =
    .next (enterState sc ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat) :=
  step_call call_cu call_dec call_opc call_src call_t call_in call_depth

end Call

/-- The callee's entry, after the `call`. -/
def sEnter : State := enterState sc ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat

/-- `n` steps from `s` at depth 1, through the text's view. -/
abbrev runT (n : Nat) (s : State) : Step :=
  runDepthV Builtins.Generated.program (TextView.size Builtins.Generated.program.text)
    (TextView.byte Builtins.Generated.program.text) 1 n s

/-- The state 120 steps into the callee, where the kernel run is split
(`Builtins/RunSplit.lean`). -/
def mid : State := (runT 120 sEnter).nextD sEnter

/-- `mid`'s registers, `pc`, CUs, regions, frames and the callee's stack frame, literally. -/
def pin : RunSplit.Pin where
  regs := fun r => [0x4bdda9d6#64, 0x0#64, 0x0#64, 0x6befb9ee91323f94#64, 0x40242031#64, 0xffffffff#64, 0x4bdda9d6#64, 0x8000000000000000#64, 0x7fb7e84e#64, 0x80484063#64, 0x200003000#64].getD r.val 0
  pc := 25546
  cu := 128
  regions := (witness 258).regions
  frames := [⟨25082, fun i => [0x40242031#64, 0x8000000000000000#64, 0x0#64, 0x0#64].getD i.val 0, 0x200002000#64⟩, ⟨0, fun i => [0x0#64, 0x0#64, 0x0#64, 0x0#64].getD i.val 0, 0x200001000#64⟩]
  memLo := 0x200002fc0#64
  bytes := [0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x40#8, 0x26#8, 0x4e#8, 0x59#8, 0xd8#8, 0x63#8, 0x40#8, 0x48#8, 0x80#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x21#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8, 0xec#8, 0x6#8, 0x1d#8, 0x65#8, 0x13#8, 0xa7#8, 0x2c#8, 0xec#8, 0xec#8, 0x6#8, 0x1d#8, 0x65#8, 0x13#8, 0xa7#8, 0x2c#8, 0xec#8, 0x26#8, 0x4e#8, 0x59#8, 0xd8#8, 0x0#8, 0x0#8, 0x0#8, 0x0#8]

set_option maxRecDepth 100000 in
theorem first_half : RunSplit.isNext (runT 120 sEnter) = true ∧ pin.Holds mid := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem second_half : (runT 170 (pin.apply mid)).isFault = true := by
  decide +kernel

/-- With 258 CUs the input runs out before it returns. -/
theorem faults : (runRet Builtins.Generated.program 300 (witness 258)).isFault = true := by
  have h1 : runDepth Builtins.Generated.program 1 120 sEnter = .next mid := by
    rw [runDepth_eq_runDepthV]; exact RunSplit.eq_next sEnter first_half.1
  rw [runRet, show (witness 258).frames.length = 1 from rfl,
    show 300 = (290 + 1) + pre from rfl, runDepth_prefix _ _ pre _ prefix_ok,
    show stepsT pre (witness 258) = sc from rfl, runDepth_step (n := 290) step_call' (by decide +kernel),
    show enterState sc ((sc.pc : Int) + 1 + callInsn.1.imm.toInt).toNat = sEnter from rfl,
    show 290 = 120 + 170 from rfl, RunSplit.runDepth_add 120 h1,
    ← RunSplit.Pin.apply_eq first_half.2, runDepth_eq_runDepthV]
  exact second_half

end Builtins.Divti3.Worst
