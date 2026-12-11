import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Generated.Program
import Builtins.Generated.Entries
import Builtins.Float.Muldf3.Impl
import Builtins.Float.Muldf3.Simp
import Builtins.Float.Muldf3.Flush

/-!
# `__muldf3`, layer 1: the spec and the annotation

`muldf3ImplSpec` says that the bytecode of `__muldf3` (entry `e`, the slot
`Generated/Entries.lean` records; `e₀` below) returns `muldf3Impl a b`
(`Builtins/Float/Muldf3/Impl.lean`) for `a = r1`, `b = r2` in `r0`, with no stores, within
195 CUs (the bound of `muldf3Spec`, the worst feasible path). `muldf3_impl`
(`Builtins/Float/Muldf3/Layer1.lean`) proves it with `vcgen_sound_split`, two theorems per
obligation (below).

**Bytecode** (slots relative to `e`; 278 slots, every jump forward except the three `goto`s
back to the join `e + 26`; 434 paths):

* `e .. e + 25`: decode the fields; an exponent field `0` or `0x7ff` (`expSpecial`) jumps to
  the special-case block at `e + 77`.
* `e + 26 ..`: the join. The 32-bit limb product (`wideMul`), the one-bit normalization,
  the overflow test (`exit` with `±inf`), then `e + 95`: the subnormal shift with sticky
  bit or the exponent field, and rounding (`muldf3RoundFinite`); `exit` at `e + 149`.
* `e + 77 .. e + 166`: NaN, infinity and zero operands (each an `exit`), then the subnormal
  tests: `a`'s `leading_zeros` at `e + 167 .. e + 213` (a branch on `0`, then smear and
  SWAR popcount), joined at `e + 214`, its shift, and `b`'s at `e + 224 .. e + 268`,
  joined at `e + 269`; both go back to `e + 26`.

**Annotation** (`ann`): seven cut points, `e + 26`, `77`, `95`, `167`, `214`, `224`, `269`,
and `e + 278` after the last `goto` (invariant `False`).
Each invariant but `I77` says that the rest of the function computes `muldf3Impl a b` from
the live registers, as a named stage of the transcription (`muldf3Core`, `muldf3RoundFinite`,
`normB`, with the `leading_zeros` value in a register after the SWAR code); `I77` lists
the decoded fields.

**Variants: the tight bound 195.** The longest syntactic path (221 CUs: the entry to
`e + 77` in 24, both `leading_zeros`, the one-bit normalization, the subnormal shift with
sticky bit) is not feasible. Each variant (`var2 w v`) is `w` when both operands are zero
or subnormal (`bothSub`: `|a|, |b| < 2^52`, the tests at `e + 164`, `e + 165`/`e + 222`)
and `v` otherwise:

| cut | `e + 26` | `77` | `95` | `167` | `214` | `224` | `269` |
|---|---|---|---|---|---|---|---|
| `bothSub` | 54 | 175 | 6 | 153 | 111 | 103 | 62 |
| otherwise | 76 | 149 | 28 | 127 | 85 | 125 | 84 |

The three facts that make the `bothSub` column and the bound `20 + 175 = 195` hold:

* *Entry.* Two subnormal operands have exponent fields `0` (`expOf_eq_zero_of_abs_lt`,
  `Builtins/Float/Muldf3/Flush.lean`), so the entry jumps to `e + 77` at `e + 21`
  (20 CUs); the 24-CU path through `e + 25` needs `a`'s field nonzero.
* *Flush.* The invariants carry, under `bothSub`, both exponent fields `0` and ranges for
  `scale` (`r9 < 256` and `r0 < 256` for the `leading_zeros` values, so `scale ∈ [-512, 24]`
  at `e + 26`), so the product's exponent at `e + 95` is in `[-2048, -948]`; then the shift
  `1 - e` exceeds 63 (`flush_of`) and only the flush to `±0` (6 CUs) is reachable, not the
  rounding (18) or the subnormal shift (28). The worst `bothSub` path is
  `20 + 22 + 42 + 8 + 41 + 8 + 48 + 6 = 195`, the witness `Builtins/Float/Muldf3/Worst.lean`.
* *One normalization otherwise.* `I167`/`I214` record `subA` (the path to `e + 167` tested
  it) and `r2 = |b|`; without `bothSub`, `b` is then normal and the path from `e + 214` to
  `b`'s `leading_zeros` is not taken (`vc_214_nbs`). So a non-`bothSub` path pays for at
  most one `leading_zeros`: at most `24 + 149 = 173` CUs.

The other paths fit the constants as they are (each obligation checks
`cost + variant_j ≤ variant_i` by `simp`).

**Proof of each obligation** (`Builtins/Float/Muldf3/{Entry,Norm,Join}.lean`): one theorem
per case, `vc_<cut>_bs` (`bothSub s0`) and `vc_<cut>_nbs` (`CutVCIf`, `EntryVCIf`, joined by
`CutVC.of_cases`, `EntryVC.of_cases`); the case hypothesis (and the facts it gives) go to
`simp`, which so decides each variant's `if` and drops the infeasible paths. Introduce
the hypotheses, unfold the invariant (`mul_inv`), execute the paths with `mul_exec` (the
`simp` of `vc_run`, on the goal only, with the invariant's equation `muldf3Impl a b = …`
among its lemmas, so the post and the next invariant become equations between two terms
that `simp` normalized together), then `mul_finish`: split the paths and the
transcription's `if`s, and close each goal by `rfl` or by the contradiction between the two
branch conditions. `mul_exec` adds three simprocs (`Builtins/Float/Muldf3/Simp.lean`): a
`goto` without its fall-through, and shifts by a register kept as `shl`/`shr` (`simp`'s
normal forms of `x.toNat % 64` differ with the order it meets the terms in). Without the
first, `simp` executes every `goto`'s fall-through too and the obligations blow up; without
the cut points at `e + 77`, `95`, `167`, `224`, the entry obligation alone took 22 GB.
-/

namespace Builtins.Float.Muldf3

open Sbpf

/-- The entry slot of `__muldf3` (`Generated/Entries.lean`), short for the obligations'
statements (a notation, so that `reduceClosedGetD` sees the `getD`). -/
scoped notation "e₀" => Option.getD (Builtins.Generated.entry "muldf3") 0

/-- The entry's `a = r1` is zero or subnormal: `|a| < 2^52`, the test at `e + 164`. -/
def subA (s0 : State) : Prop := s0.regs 1 &&& 0x7fffffffffffffff#64 < 0x10000000000000#64

/-- The entry's `b = r2` is zero or subnormal: `|b| < 2^52`, the test at `e + 165` and
`e + 222`. -/
def subB (s0 : State) : Prop := s0.regs 2 &&& 0x7fffffffffffffff#64 < 0x10000000000000#64

/-- Both operands are zero or subnormal: the only class that pays for both inline
`leading_zeros`, and in which the product always flushes to `±0`. -/
def bothSub (s0 : State) : Prop := subA s0 ∧ subB s0

instance (s0 : State) : Decidable (subA s0) := by unfold subA; infer_instance
instance (s0 : State) : Decidable (subB s0) := by unfold subB; infer_instance
instance (s0 : State) : Decidable (bothSub s0) := by unfold bothSub; infer_instance

/-- Layer 1: `r0 = muldf3Impl r1 r2`, no stores, at most 195 CUs (the bound of
`muldf3Spec`, the cost of the worst feasible path). -/
def muldf3ImplSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = muldf3Impl (s.regs 1) (s.regs 2)
  writes _ _ := False
  cuBound _ := 195

/-- At `e + 26`, the join after the classification block: the rest computes `muldf3Core` of
the live registers, `r6`/`r3` (the exponent fields of `a`/`b`), `r1` (the sign) and `r5`,
`r4`, `r7` (`muldf3Front`'s significands and `scale`). With two subnormal operands, both
exponent fields are `0` and `scale ∈ [-512, 24]`. -/
def I26 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1) ⟨s.regs 5, s.regs 4, s.regs 7⟩ ∧
  (bothSub s0 → s.regs 6 = 0#64 ∧ s.regs 3 = 0#64 ∧ s.regs 7 + 512#64 ≤ 536#64)

/-- At `e + 77`, the start of the special-case block: the decoded fields of the entry's
`a = r1`, `b = r2`, and the test that sent the path here. -/
def I77 (s0 s : State) : Prop :=
  s.regs 0 = s0.regs 1 ∧ s.regs 2 = s0.regs 2 ∧ s.regs 1 = signOf (s0.regs 1) (s0.regs 2) ∧
  s.regs 6 = expOf (s0.regs 1) ∧ s.regs 3 = expOf (s0.regs 2) ∧
  s.regs 5 = s0.regs 1 &&& 0xfffffffffffff#64 ∧ s.regs 4 = s0.regs 2 &&& 0xfffffffffffff#64 ∧
  (expSpecial (expOf (s0.regs 1)) ∨ expSpecial (expOf (s0.regs 2)))

/-- At `e + 95`, after the product, its one-bit normalization and the overflow test: the
rest is `muldf3RoundFinite` of the sign `r1`, the product `r2:r4` and the exponent `r3`.
With two subnormal operands, `r3 ∈ [-2048, -948]`, so the result flushes to `±0`
(`flush_of`). -/
def I95 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3RoundFinite (s.regs 1) (s.regs 2) (s.regs 4) (s.regs 3) ∧
  (bothSub s0 → s.regs 3 + 2048#64 ≤ 1100#64)

/-- At `e + 167`, before `leading_zeros(a_significand)` (`r5`; `r2 = b_abs`,
`r4 = b_significand`, `r8 = implicit_bit`); `a` is subnormal (or zero). -/
def I167 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      (normB (s.regs 2) (s.regs 4) (normSig (s.regs 5)) (12#64 - clz64 (s.regs 5))) ∧
  s.regs 8 = 0x10000000000000#64 ∧ subA s0 ∧ s.regs 2 = s0.regs 2 &&& 0x7fffffffffffffff#64 ∧
  (bothSub s0 → s.regs 6 = 0#64 ∧ s.regs 3 = 0#64)

/-- At `e + 214`, after `leading_zeros(a_significand)`: its value is `r9` (below `256`). -/
def I214 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      (normB (s.regs 2) (s.regs 4) (shl (s.regs 5) (normShift (s.regs 9))) (12#64 - s.regs 9)) ∧
  s.regs 8 = 0x10000000000000#64 ∧ subA s0 ∧ s.regs 2 = s0.regs 2 &&& 0x7fffffffffffffff#64 ∧
  (bothSub s0 → s.regs 6 = 0#64 ∧ s.regs 3 = 0#64 ∧ s.regs 9 < 256#64)

/-- At `e + 224`, before `leading_zeros(b_significand)` (`r4`; `r5` is the final
`a_significand`, `r7` the `scale` so far, in `[-243, 12]` with two subnormal operands). -/
def I224 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      ⟨s.regs 5, normSig (s.regs 4), s.regs 7 - clz64 (s.regs 4) + 12#64⟩ ∧
  (bothSub s0 → s.regs 6 = 0#64 ∧ s.regs 3 = 0#64 ∧ s.regs 7 + 256#64 ≤ 268#64)

/-- At `e + 269`, after `leading_zeros(b_significand)`: its value is `r0` (below `256`). -/
def I269 (s0 s : State) : Prop :=
  muldf3Impl (s0.regs 1) (s0.regs 2) =
    muldf3Core (s.regs 6) (s.regs 3) (s.regs 1)
      ⟨s.regs 5, shl (s.regs 4) (normShift (s.regs 0)), s.regs 7 - s.regs 0 + 12#64⟩ ∧
  (bothSub s0 → s.regs 6 = 0#64 ∧ s.regs 3 = 0#64 ∧ s.regs 7 + 256#64 ≤ 268#64 ∧
    s.regs 0 < 256#64)

/-- The variant of a cut point: `w` CUs still needed with two subnormal operands, `v`
otherwise. -/
def var2 (w v : Nat) (s0 _ : State) : Nat := if bothSub s0 then w else v

/-- Seven cut points: the join after the classification block (`e + 26`), the special-case
block (`e + 77`), the join before rounding (`e + 95`), and before and after each inline
`leading_zeros` (`e + 167`/`e + 214` for `a`, `e + 224`/`e + 269` for `b`). The variants
(`var2`) are the CUs still needed from there, split by `bothSub`. And `e + 278`, the slot
after the function's last `goto`, with invariant `False`: `↓muldf3ReduceJa` already skips
a `goto`'s fall-through, and the cut stops it there too, whatever function the linker
places next. -/
def ann (e : Nat) : Annot Builtins.Generated.program where
  cuts := [e + 26, e + 77, e + 95, e + 167, e + 214, e + 224, e + 269, e + 278]
  inv := fun j =>
    if j = e + 26 then some I26 else if j = e + 77 then some I77
    else if j = e + 95 then some I95 else if j = e + 167 then some I167
    else if j = e + 214 then some I214 else if j = e + 224 then some I224
    else if j = e + 269 then some I269 else if j = e + 278 then some fun _ _ => False
    else none
  variant := fun j =>
    if j = e + 26 then some (var2 54 76) else if j = e + 77 then some (var2 175 149)
    else if j = e + 95 then some (var2 6 28) else if j = e + 167 then some (var2 153 127)
    else if j = e + 214 then some (var2 111 85) else if j = e + 224 then some (var2 103 125)
    else if j = e + 269 then some (var2 62 84) else if j = e + 278 then some fun _ _ => 0
    else none

/-- `EntryVC` for the entries `s0` with `Q s0` (the entry's analogue of `CutVCIf`). -/
def EntryVCIf (p : Program) (entry : Nat) (sp : Spec) (a : Annot p) (Q : State → Prop) : Prop :=
  ∀ s0 : State, sp.pre s0 → s0.pc = entry → Q s0 →
    wpStep p sp a s0 (sp.cuBound s0) a.fuel { s0 with pc := entry } 0

/-- The entry obligation, from its two cases. -/
theorem EntryVC.of_cases {p : Program} {entry : Nat} {sp : Spec} {a : Annot p}
    (Q : State → Prop) (h : EntryVCIf p entry sp a Q)
    (h' : EntryVCIf p entry sp a fun s0 => ¬ Q s0) : EntryVC p entry sp a :=
  fun s0 hpre hpc => (Classical.em (Q s0)).elim (h s0 hpre hpc) (h' s0 hpre hpc)

/-- `Sum.elim` of an `if`: pushed into the branches (so that `muldf3Impl` reduces on each
path of `muldf3Front`). -/
theorem sum_elim_ite {α β γ : Type} (f : α → γ) (g : β → γ) (c : Prop) [Decidable c]
    (x y : α ⊕ β) : Sum.elim f g (if c then x else y) = if c then Sum.elim f g x else Sum.elim f g y :=
  apply_ite (Sum.elim f g) c x y

/-! ### The `simp` of `vc_run`, on the goal only

`mul_exec [lemmas]` is the symbolic-execution `simp` of `vc_run` (`Sbpf/VcSplit.lean`),
with `↓muldf3ReduceJa` (`goto`s without their fall-through, `Builtins/Float/Muldf3/Simp.lean`),
run on the goal only: the obligations introduce their hypotheses themselves and pass the
invariant, as an equation `muldf3Impl a b = …`, among `lemmas`, so that the post's
`muldf3Impl` is rewritten before `simp` normalizes it together with the bytecode's terms. -/

syntax (name := mulExec) "mul_exec" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| mul_exec $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      set_option linter.unusedSimpArgs false in
      set_option maxRecDepth 100000 in
      simp (config := { maxSteps := 4000000 }) [
        Sbpf.reduceFinValLit, Sbpf.reduceInt32ToUInt32, Sbpf.reduceClosedGetD, Sbpf.wpStep_succ, Sbpf.wpBody, Sbpf.wpSys,
        Sbpf.syscallOfHash, Sbpf.Syscall.cost, Sbpf.sysPre, Sbpf.sysPost, Sbpf.memOpCost,
        Sbpf.memOpBaseCost, Sbpf.cpiBytesPerUnit, Sbpf.syscallBaseCost, Sbpf.SysWrites,
        Sbpf.nonoverlapping, Sbpf.wpNext, Sbpf.wpCall, Sbpf.wpInsn,
        Sbpf.reduceDecode, Sbpf.Annot.invAt, Sbpf.Annot.varAt,
        Sbpf.cutState, Sbpf.contState, Sbpf.retState, Sbpf.enterState, Sbpf.callFrame,
        Sbpf.State.setReg_regsOf, Sbpf.regsOf_0, Sbpf.regsOf_1, Sbpf.regsOf_2, Sbpf.regsOf_3, Sbpf.regsOf_4, Sbpf.regsOf_5, Sbpf.regsOf_6, Sbpf.regsOf_7, Sbpf.regsOf_8, Sbpf.regsOf_9, Sbpf.regsOf_10,
        Sbpf.State.reg_0, Sbpf.State.reg_1, Sbpf.State.reg_2, Sbpf.State.reg_3, Sbpf.State.reg_4, Sbpf.State.reg_5, Sbpf.State.reg_6, Sbpf.State.reg_7, Sbpf.State.reg_8, Sbpf.State.reg_9, Sbpf.State.reg_10, Sbpf.State.reg_11, Sbpf.State.reg_12, Sbpf.State.reg_13, Sbpf.State.reg_14, Sbpf.State.reg_15,
        Sbpf.Footprint, Sbpf.opcCls, Sbpf.memWidth, Sbpf.alu64, Sbpf.alu32, Sbpf.operand,
        Sbpf.cond, Sbpf.Insn.immSx, Sbpf.Insn.offSx, Sbpf.Insn.imm64, Sbpf.endian,
        BitVec.ule_iff_le, BitVec.ult_iff_lt, Sbpf.ule_eq_false_iff, Sbpf.ult_eq_false_iff,
        Sbpf.maxCallDepth, Sbpf.stackFrameSize, Sbpf.stackScratch, Sbpf.stackEnd,
        Sbpf.mmStackStart, Sbpf.accOk_v3Regions, Sbpf.readLE_writeLE_self8,
        Sbpf.readLE_writeLE_self4, Sbpf.readLE_writeLE_self2, Sbpf.readLE_writeLE_self1,
        Sbpf.readLE_writeLE_offsets, Sbpf.readLE_writeLE_offsets_left,
        Sbpf.readLE_writeLE_offsets_right, Sbpf.readLE_fillMem_self, Sbpf.readLE_const, Sbpf.and_mask32, Sbpf.and_mask16, Sbpf.and_mask8, List.range_succ, -BitVec.toNat_add, -BitVec.toNat_sub,
        -BitVec.toNat_mul, ↓muldf3ReduceJa, ↓muldf3FoldShift, ↓muldf3FoldShiftR, muldf3UnfoldShiftLit, muldf3UnfoldShiftLitR, muldf3ImplSpec, $args,*]))

/-- The invariant hypothesis `h` of a cut point's obligation, unfolded (`I` its definition),
with the cut state's registers read off. -/
macro "mul_inv" h:ident I:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, ann, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, $I:ident, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

/-- After `mul_exec`: split the paths and the transcription's `if`s, and close each goal:
the two sides are the same term (`rfl`), a range fact of the `bothSub` invariants
(`bv_omega`), or the branch the transcription took contradicts the bytecode's path
(`bv_omega`, or a Boolean test both `true` and `false`). -/
macro "mul_finish" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals (try simp only [BitVec.or_zero, Sum.elim_inl, Sum.elim_inr, id_eq, true_or, or_true,
    ite_true, ite_false, muldf3UnfoldShiftLit, muldf3UnfoldShiftLitR, BitVec.reduceHShiftLeft,
    BitVec.reduceHShiftRight, BitVec.reduceAdd, BitVec.reduceSub] at *)
  all_goals first
    | with_reducible rfl
    | bv_omega
    | (exfalso; bv_omega)
    | (simp_all only [Bool.true_eq_false, not_false_eq_true, true_or, or_true, or_false, ite_true, ite_false,
        false_or]; done)))

end Builtins.Float.Muldf3
