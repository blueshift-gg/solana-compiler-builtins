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
for `a = r1`, `b = r2`, `c = r3` in `r0`, writing no memory outside its frame, within 249
CUs. `fma_impl_local` (`Builtins/Float/Fma/Layer1.lean`) proves it with `vcgen_sound_split`, one
theorem per obligation.

**Bytecode** (slots relative to `e`; 423 instructions in 453 slots, loop-free: the jumps
back go from out-of-line blocks to the joins `e + 265` (the sticky bit), `e + 269` (the
steps), `e + 291` and `e + 350` (two returns' tails) and to the `exit` at `e + 320`):

* `e .. e + 20`: the exponent fields and the special test (to `e + 104` for three normal
  operands: their significands, `D`, the sign word, all in registers).
* `e + 125 ..`: the product, the alignment (`p` at `e + 155`, `q` at `e + 179`), the sum
  (`e + 225`) or difference (`e + 242`, negated at `e + 251`), the top word's test (`e + 238`,
  `e + 261`), the sticky bit (`e + 265`), the steps (`e + 269`), the rounding (`e + 284`:
  normal at `e + 293`, `±∞` at `e + 288`, subnormal at `e + 304`).
* `e + 21 .. e + 103`: the special operands: an infinite or NaN factor (to `e + 321`), an
  infinite or NaN `z` (to `e + 447`), a zero factor (to `e + 358`), else the factors unpacked
  (spilling `|z|`, their fractions and flags and `mb` to the frame), then `z = ±0` (to
  `e + 372`: the product, `e + 403`: its top word's test) or the unpacking of `z` (`e + 80`),
  back to `e + 125`; the cold normalization at `e + 406 .. e + 446`.

**Annotation** (`fmaAnnot`): cut points `e + 21` (the special operands), `80` (the unpacking
of `z`) and `372` (the product for `z = ±0`), which read `mb` from the frame, `125` (the join
before the product), `154` (after it, so that no obligation carries the product along
several paths), `155` and `179` (the two directions of the alignment, each an obligation of
its own), `225` (the sum), `238`, `261` and `403` (the top word's tests: after the sum, the
difference, the product for `z = ±0`), `269`, `284`, `406`, `431` (the normalization and
the rounding), `321`, `447` and `358` (the special operands' returns; `358` reads `|z|` from
the frame), and `e + 453` (the slot after the last `goto`, invariant `False`, so that the
dead fall-through stops there whatever function follows). Each invariant says that the rest
computes `fmaImpl a b c` from the live registers, as a named stage of the transcription.
The variants are the longest paths from each cut point to the `exit` (`proof-aid cfg
fma`): the longest path through the function (249) is feasible, so the bound needs no
path-sensitive variant.
-/

namespace Builtins.Float.Fma

open Sbpf

/-- The entry slot of `fma` in its own code (`Generated.Code.fma.prog`), short for the
obligations' statements. -/
scoped notation "e₀" => (0 : Nat)

/-- The code of `fma` is a leaf: it stays in its slots and calls nothing. -/
theorem fma_leaf : Builtins.Generated.Code.fma.LeafOk := by leaf_ok

/-- Layer 1: `r0 = fmaImpl r1 r2 r3`, no stores outside the frame, at most 249 CUs. -/
def fmaImplSpec : Spec :=
  { fmaSpec with post := fun s s' => s'.regs 0 = fmaImpl (s.regs 1) (s.regs 2) (s.regs 3) }

/-- The entry's result, as the invariants state it. -/
abbrev res (s0 : State) : BitVec 64 := fmaImpl (s0.regs 1) (s0.regs 2) (s0.regs 3)

/-- `e + 21`: a special operand; `a`, `b`, `c` (`r1`, `r2`, `r3`) and the exponent fields
`ea`, `eb`, `ec` (`r8`, `r7`, `r4`). -/
def I21 (s0 s : State) : Prop :=
  fmaCold (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 8) (s.regs 7) (s.regs 4) = res s0

/-- `e + 321`: an infinite or NaN factor: `a`, `b`, `c` (`r1`, `r2`, `r3`), `ec` (`r4`). -/
def I321 (s0 s : State) : Prop :=
  fmaInf (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 4) = res s0

/-- `e + 447`: finite factors and an infinite or NaN `z` (`r3`, and in `r0`). -/
def I447 (s0 s : State) : Prop := fmaZSpec (s.regs 3) (s.regs 0) = res s0

/-- `e + 358`: a zero product: `z` (`r3`, and in `r0`), the product's sign bit (`r6`), `|z|`
in the frame (`r10 - 16`). -/
def I358 (s0 s : State) : Prop :=
  fmaZeroP (readLE s.mem (s.regs 10 + 0xfffffffffffffff0#64) 8) (s.regs 6) (s.regs 3) (s.regs 0) =
    res s0

/-- `e + 80`: a nonzero `z` to unpack: `ma` (`r0`), the unpacked exponents `eb`, `ea`
(`r7`, `r9`), `c`, `ec` (`r3`, `r4`), `b ^ a` (`r5`), the product's sign bit (`r6`); `mb` in
the frame (`r10 - 24`). -/
def I80 (s0 s : State) : Prop :=
  fmaUnpackZ (s.regs 0) (s.regs 7) (s.regs 9) (s.regs 3) (s.regs 4) (s.regs 5) (s.regs 6)
    (readLE s.mem (s.regs 10 + 0xffffffffffffffe8#64) 8) = res s0

/-- `e + 372`: `z = ±0`: `ma`, `|x|`, `|y|` (`r0`, `r1`, `r2`), the unpacked exponents `ea`,
`eb` (`r9`, `r7`), the product's sign bit (`r6`); `mb` in the frame (`r10 - 24`). -/
def I372 (s0 s : State) : Prop :=
  fmaZ0 (s.regs 0) (s.regs 1) (s.regs 2) (readLE s.mem (s.regs 10 + 0xffffffffffffffe8#64) 8)
    (s.regs 9) (s.regs 7) (s.regs 6) = res s0

/-- `e + 125`: the join of the normal operands and the unpacked special ones: the significands
(`r1`, `r2`, `r3`), `D` (`r7`), the exponent `r4`, the sign word `r5`. -/
def I125 (s0 s : State) : Prop :=
  fmaMain (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 7) (s.regs 4) (s.regs 5) = res s0

/-- `e + 154`: after the product (`ph`, `pl` in `r0`, `r8`), `qh = m_z << 8` (`r1`), `m_z`
(`r3`), `D` (`r7`), the exponent `r4`, the sign word `r5`. -/
def I154 (s0 s : State) : Prop :=
  fmaAlign (s.regs 0) (s.regs 8) (s.regs 1) (s.regs 3) (s.regs 7) (s.regs 4) (s.regs 5) = res s0

/-- `e + 179`: `z` is shifted (registers as at `e + 154`). -/
def I179 (s0 s : State) : Prop :=
  fmaAlignQ (s.regs 0) (s.regs 8) (s.regs 1) (s.regs 3) (s.regs 7) (s.regs 4) (s.regs 5) = res s0

/-- `e + 155`: the product is shifted (registers as at `e + 154`). -/
def I155 (s0 s : State) : Prop :=
  fmaAlignP (s.regs 0) (s.regs 8) (s.regs 1) (s.regs 7) (s.regs 4) (s.regs 5) = res s0

/-- `e + 225`: the aligned `ph`, `pl`, `qh`, `ql` (`r7`, `r8`, `r1`, `r3`), the exponent `r4`,
the sign word `r5`. -/
def I225 (s0 s : State) : Prop :=
  fmaSum (s.regs 7) (s.regs 8) (s.regs 1) (s.regs 3) (s.regs 4) (s.regs 5) = res s0

/-- `e + 238`, `e + 261`, `e + 403`: the sum `sh`, `sl` (`r7`, `r8`), the exponent `r4`, the
sign bit `r6` (after the sum, the difference, the product for `z = ±0`). -/
def I238 (s0 s : State) : Prop := fmaNorm (s.regs 7) (s.regs 8) (s.regs 4) (s.regs 6) = res s0

/-- `e + 269`: the word `r7` to normalize, the exponent `r4`, the sign bit `r6`. -/
def I269 (s0 s : State) : Prop := fmaSteps (s.regs 7) (s.regs 4) (s.regs 6) = res s0

/-- `e + 284`: before the rounding. -/
def I284 (s0 s : State) : Prop := fmaRound (s.regs 7) (s.regs 4) (s.regs 6) = res s0

/-- `e + 406`: a top word below `2^54` (`sh`, `sl` in `r7`, `r8`). -/
def I406 (s0 s : State) : Prop :=
  fmaColdNorm (s.regs 7) (s.regs 8) (s.regs 4) (s.regs 6) = res s0

/-- `e + 431`: after the shifts by 32, 16, 8 (`r1` their sum). -/
def I431 (s0 s : State) : Prop :=
  fmaFunnel (s.regs 7) (s.regs 8) (s.regs 1) (s.regs 4) (s.regs 6) = res s0

/-- Eighteen cut points and the end slot (see the module doc); the variants are the longest
paths to the exit. -/
def fmaAnnot (e : Nat) : Annot Builtins.Generated.Code.fma.prog where
  cuts := [e + 21, e + 80, e + 125, e + 154, e + 155, e + 179, e + 225, e + 238, e + 261,
    e + 269, e + 284, e + 321, e + 358, e + 372, e + 403, e + 406, e + 431, e + 447,
    e + 453]
  inv j :=
    if j = e + 21 then some I21 else if j = e + 80 then some I80
    else if j = e + 125 then some I125 else if j = e + 154 then some I154
    else if j = e + 155 then some I155 else if j = e + 179 then some I179
    else if j = e + 225 then some I225 else if j = e + 238 then some I238
    else if j = e + 261 then some I238 else if j = e + 403 then some I238
    else if j = e + 269 then some I269 else if j = e + 284 then some I284
    else if j = e + 321 then some I321 else if j = e + 358 then some I358
    else if j = e + 372 then some I372 else if j = e + 406 then some I406
    else if j = e + 431 then some I431 else if j = e + 447 then some I447
    else if j = e + 453 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 21 then some fun _ _ => 228 else if j = e + 80 then some fun _ _ => 174
    else if j = e + 125 then some fun _ _ => 152 else if j = e + 154 then some fun _ _ => 123
    else if j = e + 155 then some fun _ _ => 122 else if j = e + 179 then some fun _ _ => 116
    else if j = e + 225 then some fun _ _ => 96 else if j = e + 238 then some fun _ _ => 75
    else if j = e + 261 then some fun _ _ => 75 else if j = e + 403 then some fun _ _ => 74
    else if j = e + 269 then some fun _ _ => 33 else if j = e + 284 then some fun _ _ => 21
    else if j = e + 321 then some fun _ _ => 30 else if j = e + 358 then some fun _ _ => 7
    else if j = e + 372 then some fun _ _ => 105 else if j = e + 406 then some fun _ _ => 72
    else if j = e + 431 then some fun _ _ => 49 else if j = e + 447 then some fun _ _ => 5
    else if j = e + 453 then some fun _ _ => 0
    else none

/-- The invariant hypothesis `h` of a cut point's obligation, unfolded (`I` its definition),
with the cut state's registers read off. -/
macro "fma_inv" h:ident I:ident : tactic => `(tactic|
  simp only [Sbpf.Annot.invAt, fmaAnnot, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Option.elim, $I:ident, res, Sbpf.cutState, Sbpf.reduceFinValLit, reduceIte] at $h:ident)

theorem fma_slt_zero_self : (0#64).slt 0#64 = false := by decide

/-- The bytecode's test for a nonnegative word (`if r s> -1`) as the transcription's
(`r.slt 0`), so that contradictory paths meet the same atom. -/
theorem fma_neg1_slt (x : BitVec 64) : (0xffffffffffffffff#64).slt x = !(x.slt 0#64) := by
  simp only [BitVec.slt]
  rw [show (0xffffffffffffffff#64).toInt = -1 from rfl, show (0#64).toInt = 0 from rfl]
  by_cases h : x.toInt < 0
  · simp [h]; omega
  · simp [h]; omega

/-- The `simp` of `muldf3_exec` on the hypotheses too (the branch conditions of the
transcription, which `split` introduces as they are written, in the normal form of the
bytecode's path conditions). -/
macro "fma_hyps" : tactic => `(tactic| (
  set_option linter.unusedSimpArgs false in
  set_option maxRecDepth 100000 in
  simp (config := { maxSteps := 4000000 }) [-BitVec.toNat_add, -BitVec.toNat_sub,
    -BitVec.toNat_mul, ↓Muldf3.muldf3FoldShift, ↓Muldf3.muldf3FoldShiftR,
    Muldf3.muldf3UnfoldShiftLit, Muldf3.muldf3UnfoldShiftLitR, fma_neg1_slt] at *))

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
