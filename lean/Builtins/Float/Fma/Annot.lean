import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Fma.Spec
import Builtins.Float.Fma.Impl
import Builtins.Float.Muldf3.Simp
import Builtins.Generated.Code.Fma
import Builtins.Contains

/-!
# `fma`, layer 1: the spec and the annotation

`fmaImplSpec` says that the bytecode of `fma` (`Builtins.Generated.Code.fma`, from slot
`e = 0` of `Code.fma.prog`) returns `fmaImpl a b c` (`Builtins/Float/Fma/Impl.lean`)
for `a = r1`, `b = r2`, `c = r3` in `r0`, writing no memory outside its frame, within 265
CUs. `fma_impl_local` (`Builtins/Float/Fma/Layer1.lean`) proves it with `vcgen_sound_split`, one
theorem per obligation.

**Bytecode** (slots relative to `e`; 376 instructions in 398 slots, loop-free: the jumps
back go from out-of-line blocks to the joins `e + 56`, `e + 88`, `e + 213`, `e + 221`, and
to the `exit` at `e + 283`):

* `e .. e + 20`: the exponent fields and the special test (to `e + 21`); `e + 65 ..
  e + 87`: three normal operands' significands, `D`, the sign word (spilled to
  `r10 - 8`).
* `e + 88 ..`: the product, the alignment (`q` at `e + 142`, `p` at `e + 118`), the sign
  word reloaded (`e + 188`), the sum (`e + 192`) or difference (`e + 203`, negated at
  `e + 256`), the top word's test (`e + 213`), the steps (`e + 221`), the rounding
  (`e + 236`: normal at `e + 245`, `±∞` at `e + 240`, subnormal at `e + 267`), the cold
  normalization (`e + 284 .. e + 326`).
* `e + 21 .. e + 64`, `e + 327 .. e + 343`: the special operands (spilling `eb`, `ec`, `|c|`,
  the signs to the frame), then `e + 344 .. e + 397`: the unpacking, back to `e + 88`.

**Annotation** (`fmaAnnot`): cut points `e + 21` (the special operands), `88` (the join
before the product), `117` (after it, so that no obligation carries the product along
several paths), `142` and `118` (the two directions of the alignment, each an obligation of
its own; the sign word is in the frame, which their invariants read), `189` (after the reload of the sign word: no later invariant mentions
the frame), `213`, `221`, `236`, `284`, `310`, `344` (the unpacking: the special tests' obligation stays small; `eb`, `ec` and
`b ^ a` are in the frame, which its invariant reads), and `e + 398` (the slot after the last `goto`, invariant `False`, so that the dead
fall-through stops there whatever function follows). Each invariant says that the rest
computes `fmaImpl a b c` from the live registers, as a named stage of the transcription.
The variants are the longest paths from each cut point to the `exit` (`proof-aid cfg
fma`): the longest path through the function (265) is feasible, so the bound needs no
path-sensitive variant.
-/

namespace Builtins.Float.Fma

open Sbpf

/-- The entry slot of `fma` in its own code (`Generated.Code.fma.prog`), short for the
obligations' statements. -/
scoped notation "e₀" => (0 : Nat)

/-- The code of `fma` is a leaf: it stays in its slots and calls nothing. -/
theorem fma_leaf : Builtins.Generated.Code.fma.LeafOk := by leaf_ok

/-- Layer 1: `r0 = fmaImpl r1 r2 r3`, no stores outside the frame, at most 265 CUs. -/
def fmaImplSpec : Spec :=
  { fmaSpec with post := fun s s' => s'.regs 0 = fmaImpl (s.regs 1) (s.regs 2) (s.regs 3) }

/-- The entry's result, as the invariants state it. -/
abbrev res (s0 : State) : BitVec 64 := fmaImpl (s0.regs 1) (s0.regs 2) (s0.regs 3)

/-- `e + 21`: a special operand; `a`, `b`, `c` (`r1`, `r2`, `r7`) and the exponent fields
`ea`, `eb`, `ec` (`r8`, `r6`, `r3`). -/
def I21 (s0 s : State) : Prop :=
  fmaCold (s.regs 1) (s.regs 2) (s.regs 7) (s.regs 8) (s.regs 6) (s.regs 3) = res s0

/-- `e + 344`: the unpacking: `a`, `b`, `c` (`r1`, `r2`, `r6`), the exponent field `ea`
(`r8`), the product's sign bit (`r5`); `eb`, `ec` and `b ^ a` in the frame (`r10 - 24`,
`r10 - 32`, `r10 - 8`). -/
def I344 (s0 s : State) : Prop :=
  fmaUnpack (s.regs 1) (s.regs 2) (s.regs 6) (s.regs 8) (s.regs 5)
    (readLE s.mem (s.regs 10 + 0xffffffffffffffe8#64) 8)
    (readLE s.mem (s.regs 10 + 0xffffffffffffffe0#64) 8)
    (readLE s.mem (s.regs 10 + 0xfffffffffffffff8#64) 8) = res s0

/-- `e + 88`: the join of the normal operands and the unpacked special ones: the significands
(`r1`, `r2`, `r7`), `D` (`r6`), the exponent `r5`; the sign word in the frame (`r10 - 8`). -/
def I88 (s0 s : State) : Prop :=
  fmaMain (s.regs 1) (s.regs 2) (s.regs 7) (s.regs 6) (s.regs 5)
    (readLE s.mem (s.regs 10 + 0xfffffffffffffff8#64) 8) = res s0

/-- `e + 117`: after the product (`ph`, `pl` in `r0`, `r4`), `qh = m_z << 8` (`r2`), `m_z`
(`r7`), `D` (`r6`), the exponent `r5`; the sign word in the frame (`r10 - 8`, as the entry and
the unpacking spill it). -/
def I117 (s0 s : State) : Prop :=
  fmaAlign (s.regs 0) (s.regs 4) (s.regs 2) (s.regs 7) (s.regs 6) (s.regs 5)
    (readLE s.mem (s.regs 10 + 0xfffffffffffffff8#64) 8) = res s0

/-- `e + 142`: `z` is shifted (registers as at `e + 117`). -/
def I142 (s0 s : State) : Prop :=
  fmaAlignQ (s.regs 0) (s.regs 4) (s.regs 2) (s.regs 7) (s.regs 6) (s.regs 5)
    (readLE s.mem (s.regs 10 + 0xfffffffffffffff8#64) 8) = res s0

/-- `e + 118`: the product is shifted (registers as at `e + 117`). -/
def I118 (s0 s : State) : Prop :=
  fmaAlignP (s.regs 0) (s.regs 4) (s.regs 2) (s.regs 6) (s.regs 5)
    (readLE s.mem (s.regs 10 + 0xfffffffffffffff8#64) 8) = res s0

/-- `e + 188`: the aligned `ph`, `pl`, `qh`, `ql` (`r1`, `r4`, `r2`, `r7`), the exponent `r5`;
the sign word still in the frame (`r10 - 8`), reloaded here. -/
def I188 (s0 s : State) : Prop :=
  fmaSum (s.regs 1) (s.regs 4) (s.regs 2) (s.regs 7) (s.regs 5)
    (readLE s.mem (s.regs 10 + 0xfffffffffffffff8#64) 8) = res s0

/-- `e + 213`: the sum `sh`, `sl` (`r1`, `r4`), the exponent `r5`, the sign bit `r2`. -/
def I213 (s0 s : State) : Prop := fmaNorm (s.regs 1) (s.regs 4) (s.regs 5) (s.regs 2) = res s0

/-- `e + 221`: the word `r1` to normalize, the exponent `r5`, the sign bit `r2`. -/
def I221 (s0 s : State) : Prop := fmaSteps (s.regs 1) (s.regs 5) (s.regs 2) = res s0

/-- `e + 236`: before the rounding. -/
def I236 (s0 s : State) : Prop := fmaRound (s.regs 1) (s.regs 5) (s.regs 2) = res s0

/-- `e + 284`: a top word below `2^54`. -/
def I284 (s0 s : State) : Prop :=
  fmaColdNorm (s.regs 1) (s.regs 4) (s.regs 5) (s.regs 2) = res s0

/-- `e + 310`: after the shifts by 32, 16, 8 (`r3` their sum, `r6` the exponent). -/
def I310 (s0 s : State) : Prop :=
  fmaFunnel (s.regs 1) (s.regs 4) (s.regs 3) (s.regs 6) (s.regs 2) = res s0

/-- Thirteen cut points and the end slot (see the module doc); the variants are the longest
paths to the exit. -/
def fmaAnnot (e : Nat) : Annot Builtins.Generated.Code.fma.prog where
  cuts := [e + 21, e + 88, e + 117, e + 118, e + 142, e + 188, e + 213, e + 221, e + 236, e + 284, e + 310,
    e + 344, e + 398]
  inv j :=
    if j = e + 21 then some I21 else if j = e + 88 then some I88
    else if j = e + 117 then some I117 else if j = e + 118 then some I118
    else if j = e + 142 then some I142
    else if j = e + 188 then some I188
    else if j = e + 213 then some I213 else if j = e + 221 then some I221
    else if j = e + 236 then some I236 else if j = e + 284 then some I284
    else if j = e + 310 then some I310 else if j = e + 344 then some I344
    else if j = e + 398 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 21 then some fun _ _ => 244 else if j = e + 88 then some fun _ _ => 157
    else if j = e + 117 then some fun _ _ => 128 else if j = e + 118 then some fun _ _ => 127
    else if j = e + 142 then some fun _ _ => 121
    else if j = e + 188 then some fun _ _ => 101
    else if j = e + 213 then some fun _ _ => 77 else if j = e + 221 then some fun _ _ => 33
    else if j = e + 236 then some fun _ _ => 21 else if j = e + 284 then some fun _ _ => 74
    else if j = e + 310 then some fun _ _ => 50 else if j = e + 344 then some fun _ _ => 209
    else if j = e + 398 then some fun _ _ => 0
    else none

/-- The invariant hypothesis `h` of a cut point's obligation, unfolded (`I` its definition),
with the cut state's registers read off. -/
macro "fma_inv" h:ident I:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, fmaAnnot, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, $I:ident, res, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

theorem fma_slt_zero_self : (0#64).slt 0#64 = false := by decide

/-- The `simp` of `muldf3_exec` on the hypotheses too (the branch conditions of the
transcription, which `split` introduces as they are written, in the normal form of the
bytecode's path conditions). -/
macro "fma_hyps" : tactic => `(tactic| (
  set_option linter.unusedSimpArgs false in
  set_option maxRecDepth 100000 in
  simp (config := { maxSteps := 4000000 }) [-BitVec.toNat_add, -BitVec.toNat_sub,
    -BitVec.toNat_mul, ↓Muldf3.muldf3FoldShift, ↓Muldf3.muldf3FoldShiftR,
    Muldf3.muldf3UnfoldShiftLit, Muldf3.muldf3UnfoldShiftLitR] at *))

/-- After `muldf3_exec` (run without unfolding the transcription, which keeps the symbolic
execution small; then `clear` the invariant hypothesis): split the paths, unfold the
transcription's stages `defs` on each and split their `if`s, and close each goal: the two
sides are the same term (`rfl`), or a branch the transcription took contradicts the
bytecode's path (a Boolean test both `true` and `false`, or `bv_omega`). -/
syntax (name := fmaClose) "fma_close" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| fma_close $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      all_goals vcgen_split
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals (try simp only [$args,*])
      all_goals (repeat' split)
      all_goals (try muldf3_exec [])
      all_goals (try fma_hyps)
      all_goals (try simp only [BitVec.or_zero, BitVec.sub_zero, BitVec.add_zero, BitVec.or_eq_zero_iff, ite_true, ite_false,
        Muldf3.muldf3UnfoldShiftLit, Muldf3.muldf3UnfoldShiftLitR, BitVec.reduceHShiftLeft,
        BitVec.reduceHShiftRight, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceXOr,
        BitVec.reduceAnd, BitVec.reduceOr] at *)
      all_goals first
        | with_reducible rfl
        | (simp_all only [Bool.not_eq_true, Bool.true_eq_false, Bool.false_eq_true]; done)
        | (simp only [Bool.false_eq_true, fma_slt_zero_self] at *; done)
        | (bv_omega; done)
        | (exfalso; bv_omega)))

end Builtins.Float.Fma
