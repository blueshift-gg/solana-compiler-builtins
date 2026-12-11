import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Float.Fmaf.Spec
import Builtins.Float.Fmaf.Impl
import Builtins.Float.Muldf3.Simp
import Builtins.Generated.Code.Fmaf
import Builtins.Contains

/-!
# `fmaf`, layer 1: the spec and the annotation

`fmafImplSpec` says that the bytecode of `fmaf` (`Builtins.Generated.Code.fmaf`, from slot
`e = 0` of `Code.fmaf.prog`) returns `fmafImpl a b c` (`Builtins/Float/Fmaf/Impl.lean`)
for `a = r1`, `b = r2`, `c = r3` in `r0`, writing no memory outside its frame, within 165
CUs. `fmaf_impl_local` (`Builtins/Float/Fmaf/Layer1.lean`) proves it with `vcgen_sound_split`, one
theorem per obligation.

**Bytecode** (slots relative to `e`; 220 instructions in 230 slots, loop-free: the jumps
back go from out-of-line blocks to the joins `e + 36`, `e + 61`, `e + 94`, `e + 112` and to
the shared tails at `e + 170`, `e + 174`, `e + 175`):

* `e .. e + 29`: the signs, the exponent fields and the three special tests (to `e + 152`);
  `e + 30 .. e + 35`: three normal operands' significands.
* `e + 36 ..`: the product, the alignment (`fmafJam`), the sum (`e + 61`, `e + 82`), the
  zero test (`e + 84`), the normalization (`e + 86 .. e + 116`, with its first four steps
  at `e + 91 .. e + 108` and `e + 226`), the rounding (`e + 117`: normal at `e + 139`, `±∞`
  at `e + 173`, subnormal at `e + 122`); the `exit` at `e + 175`.
* `e + 152 ..`: the special operands (the NaN, infinity and zero tests, spilling `|a|`,
  `|b|`, `|c|` to the frame), then `e + 195 .. e + 223`: the unpacking, back to `e + 36`.

**Annotation** (`fmafAnnot`): cut points `e + 36`, `61`, `82`, `86`, `109`, `117`, `152`, `195` (the unpacking, so that the special tests' obligation stays
small), and `e + 230`
(the slot after the last `goto`, invariant `False`, so that the dead fall-through stops
there whatever function follows). Each invariant says that the rest computes
`fmafImpl a b c` from the live registers, as a named stage of the transcription. The
variants are the longest paths from each cut point to the `exit` (`proof-aid cfg fmaf`):
the longest path through the function (165) is feasible, so the bound needs no
path-sensitive variant.
-/

namespace Builtins.Float.Fmaf

open Sbpf

/-- The entry slot of `fmaf` in its own code (`Generated.Code.fmaf.prog`), short for the
obligations' statements. -/
scoped notation "e₀" => (0 : Nat)

/-- The code of `fmaf` is a leaf: it stays in its slots and calls nothing. -/
theorem fmaf_leaf : Builtins.Generated.Code.fmaf.LeafOk := by leaf_ok

/-- Layer 1: `r0 = fmafImpl r1 r2 r3`, no stores outside the frame, at most 165 CUs. -/
def fmafImplSpec : Spec :=
  { fmafSpec with post := fun s s' => s'.regs 0 = fmafImpl (s.regs 1) (s.regs 2) (s.regs 3) }

/-- The entry's result, as the invariants state it. -/
abbrev res (s0 : State) : BitVec 64 := fmafImpl (s0.regs 1) (s0.regs 2) (s0.regs 3)

/-- `e + 36`: the join of the normal operands and the unpacked special ones. -/
def I36 (s0 s : State) : Prop :=
  fmafMain (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 4) (s.regs 5) (s.regs 6) (s.regs 7)
    (s.regs 8) = res s0

/-- `e + 61`: the difference of the aligned `r1`, `r3` (exponent `r6`, signs `r4`, `r5`). -/
def I61 (s0 s : State) : Prop :=
  fmafSub (s.regs 1) (s.regs 3) (s.regs 6) (s.regs 4) (s.regs 5) = res s0

/-- `e + 82`: their sum. -/
def I82 (s0 s : State) : Prop := fmafAdd (s.regs 1) (s.regs 3) (s.regs 6) (s.regs 4) = res s0

/-- `e + 86`: the nonzero sum `r1`, the exponent `r6` of its last bit, the sign `r4`. -/
def I86 (s0 s : State) : Prop := fmafNorm (s.regs 1) (s.regs 6) (s.regs 4) = res s0

/-- `e + 109`: before the last two steps of the normalization (`r2` the biased exponent). -/
def I109 (s0 s : State) : Prop := fmafNorm2 (s.regs 1) (s.regs 2) (s.regs 4) = res s0

/-- `e + 117`: before the rounding. -/
def I117 (s0 s : State) : Prop := fmafRound (s.regs 1) (s.regs 2) (s.regs 4) = res s0

/-- `e + 152`: a special operand; the arguments and the fields as the entry left them. -/
def I152 (s0 s : State) : Prop :=
  fmafCold (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 4) (s.regs 5) (s.regs 6) (s.regs 7)
    (s.regs 8) = res s0

/-- `e + 195`: the unpacking, after the special tests (which spill to the frame). -/
def I195 (s0 s : State) : Prop :=
  fmafUnpack (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 4) (s.regs 5) (s.regs 6) (s.regs 7)
    (s.regs 8) = res s0

/-- Nine cut points (see the module doc); the variants are the longest paths to the exit. -/
def fmafAnnot (e : Nat) : Annot Builtins.Generated.Code.fmaf.prog where
  cuts := [e + 36, e + 61, e + 82, e + 86, e + 109, e + 117, e + 152, e + 195, e + 230]
  inv j :=
    if j = e + 36 then some I36 else if j = e + 61 then some I61
    else if j = e + 82 then some I82 else if j = e + 86 then some I86
    else if j = e + 109 then some I109 else if j = e + 117 then some I117
    else if j = e + 152 then some I152 else if j = e + 195 then some I195
    else if j = e + 230 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 36 then some fun _ _ => 84 else if j = e + 61 then some fun _ _ => 60
    else if j = e + 82 then some fun _ _ => 58 else if j = e + 86 then some fun _ _ => 54
    else if j = e + 109 then some fun _ _ => 32 else if j = e + 117 then some fun _ _ => 23
    else if j = e + 152 then some fun _ _ => 137 else if j = e + 195 then some fun _ _ => 113
    else if j = e + 230 then some fun _ _ => 0
    else none

/-- The invariant hypothesis `h` of a cut point's obligation, unfolded (`I` its definition),
with the cut state's registers read off. -/
macro "fmaf_inv" h:ident I:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, fmafAnnot, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, $I:ident, res, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

theorem fmaf_slt_zero_self : (0#64).slt 0#64 = false := by decide

/-- After `muldf3_exec` (run without unfolding the transcription, which keeps the symbolic
execution small; then `clear` the invariant hypothesis): split the paths, unfold the
transcription's stages `defs` on each and split their `if`s, and close each goal: the two
sides are the same term (`rfl`), or a branch the transcription took contradicts the
bytecode's path (a Boolean test both `true` and `false`, or `bv_omega`). -/
syntax (name := fmafClose) "fmaf_close" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| fmaf_close $[[$args,*]]?) => do
    let args := args.map (·.getElems) |>.getD #[]
    `(tactic| (
      all_goals vcgen_split
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals (try simp only [$args,*])
      all_goals (repeat' split)
      all_goals (try muldf3_exec [])
      all_goals (try simp only [BitVec.or_zero, ite_true, ite_false,
        Muldf3.muldf3UnfoldShiftLit, Muldf3.muldf3UnfoldShiftLitR, BitVec.reduceHShiftLeft,
        BitVec.reduceHShiftRight, BitVec.reduceAdd, BitVec.reduceSub, BitVec.reduceXOr,
        BitVec.reduceAnd, BitVec.reduceOr] at *)
      all_goals first
        | with_reducible rfl
        | (simp_all only [Bool.not_eq_true, Bool.true_eq_false, Bool.false_eq_true]; done)
        | (simp only [Bool.false_eq_true, fmaf_slt_zero_self] at *; done)
        | (bv_omega; done)
        | (exfalso; bv_omega)))

end Builtins.Float.Fmaf
