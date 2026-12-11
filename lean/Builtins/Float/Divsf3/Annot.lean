import Sbpf.VcgenTac
import Sbpf.VcSplit
import Builtins.Generated.Code.Divsf3
import Builtins.Contains
import Builtins.Float.Divsf3.Impl

/-!
# `__divsf3`, layer 1: the spec and the annotation

`divsf3ImplSpec`: the shipped bytecode of `__divsf3` returns `divsf3Impl a b`
(`Builtins/Float/Divsf3/Impl.lean`) for the registers `a = r1`, `b = r2`, writes no
memory, and takes at most 84 CUs. It is proved by `vcgen_sound_split` with eight cut
points (`Builtins/Float/Divsf3/Layer1.lean`), each obligation a theorem of its own
(`Divsf3/{OblEntry,Obl29,Obl}.lean`).

The bytecode (`e` the entry; 136 slots, loop-free):

```
e+0   fields: r3 = sgn, r5 = sig b, r4 = sig a, r2 = ex b, r1 = ex a
e+15  if r1 > 0x7effffff goto e+29 ; if r2 > 0x7effffff goto e+29
e+17  if r5 > r4 goto e+133           ; `n < d`: r2 += 2^23, r4 <<= 1, goto e+18
e+18  q = (r4 << 24) / r5, e = r1 - r2 + (126 << 23); a normal result (e+23 .. e+28)
e+54  e >>s 23: an overflow (goto e+45), a zero, or a subnormal result (e+60 .. e+80)
e+29  |a| = r1 + r4 (r7), |b| = r2 + r5 (r6); the special operands (e+41, e+48, e+88),
      `±∞` at the join e+45
e+81  `a` subnormal: the search (`norm16`) on r7 into r4, r1, joining at e+101
e+110 `b` subnormal: the search on r6 into r5, r2, joining at e+122, then e+17 or e+18
e+135 goto e+18 (the last instruction)
```

Cut points, by offset (invariants in terms of the entry registers `a = s0.r1`,
`b = s0.r2`; the rest of the computation from the cut equals `divsf3Impl a b`):

* `e + 18`: `tail18 r1 r2 r3 r4 r5`, `r5 ≠ 0` (the divisor), and with a subnormal `b`
  the exponent register `e` nonnegative (`tailE`).
* `e + 29`: the cold path (`a` or `b` zero, subnormal, infinite or NaN), with the fields of
  the entry in `r1` .. `r5`. Not needed for the proof: it splits the entry's symbolic run,
  whose kernel check otherwise peaks at about 3.9 GB.
* `e + 45`: the result `sg | ∞`. A join of backward jumps: without the cut, the dead
  fall-through of the `goto` at `e + 53` would run around it again.
* `e + 81`: both operands finite and nonzero (`|a|` in `r7`, `|b|` in `r6`), `restA`.
* `e + 101`: `a`'s search after its first step (`norm4` on `r4`, `r1`), then `restB` with
  `b`'s registers `r2`, `r5`, `r6`; `r1` is `0`, `-8·2^23` or `-16·2^23`, and `r0` the
  constant `2^23` the bytecode tests `|b|` against at `e + 110`.
* `e + 110`: `restB r1 r4 r2 r5 r6 r3`, with `r1` the exponent register of a normal or
  normalized `a`: `(Ea - 1)·2^23` with `-22 ≤ Ea ≤ 254` (`ExpOk`); `r0 = 2^23`.
* `e + 122`: `b`'s search after its first step (`norm4` on `r5`, `r2`), then `tail17`;
  `r1` as at `e + 110`, `r2` is `0`, `-8·2^23` or `-16·2^23`, and `b` subnormal.
* `e + 136`: the slot after the final `goto`, with invariant `False`, so that the symbolic
  run of that `goto`'s dead fall-through stops there, whatever function follows.

**CU bound** (84, the worst feasible path; tight by `divsf3_not_cu83`). The variants
bound the CUs still needed, as functions of the entry state only (a variant that reads
the current state makes the kernel unfold it on the symbolic states). From `e + 18`, a
normal result or an overflow costs 11 and a zero or subnormal result at most 33. A
subnormal divisor (`SubB`) keeps the quotient at least `2^-23` (`I18`'s last clause, from
`ExpOk` at `e + 122`), so then `V18 = 11`: the variant at `e + 122` is `13 + 11 = 24`, at
`e + 110` `max (7 + 24, 6 + 33) = 39`, at `e + 101` `9 + 39 = 48`, and at `e + 81`, with a
subnormal dividend (`SubA`), `9 + 48 = 57`, else `3 + 39 = 42`. From `e + 29`, `e + 81` is
12 CUs away, so the variant there is `12 + 57 = 69` with `SubA`, else `12 + 42 = 54`. The
entry pays at most `15 + 69 = 84` (a subnormal dividend whose search starts at the 8-bit
step, a normal divisor and a subnormal quotient); its one costlier prefix (through `e + 16`
with a normal `a`, 16 CUs) reaches `e + 29` without `SubA`, where 54 remain.
-/

open Sbpf

namespace Builtins.Float.Divsf3

/-- Layer 1 of `__divsf3`: `r0` is the transcription `divsf3Impl` of the entry `r1`, `r2`;
no writes; at most 84 CUs. -/
def divsf3ImplSpec : Spec where
  pre _ := True
  post s s' := s'.regs 0 = divsf3Impl (s.regs 1) (s.regs 2)
  writes _ _ := False
  cuBound _ := 84

/-- The exponent register `e` at `e + 18`: below `2^63` (`msb` clear) it gives a normal
result or an overflow (11 CUs to the exit), not a zero or subnormal one (at most 33). -/
def tailE (s : State) : BitVec 64 := s.regs 1 - s.regs 2 + 0x3f000000#64

/-- An exponent register `(E - 1)·2^23` with `-22 ≤ E ≤ 254`. -/
def ExpOk (x : BitVec 64) : Prop :=
  x.toNat ≤ 253 * 2 ^ 23 ∨ 2 ^ 64 - 23 * 2 ^ 23 ≤ x.toNat

/-- The start of a search's exponent register. -/
def StartOk (x : BitVec 64) : Prop :=
  x = 0#64 ∨ x = 0xfffffffffc000000#64 ∨ x = 0xfffffffff8000000#64

/-- `a` is subnormal (or zero): its exponent field is `0`. -/
def SubA (s0 : State) : Prop := s0.regs 1 &&& 0x7f800000#64 = 0#64

/-- `b` is subnormal (or zero). -/
def SubB (s0 : State) : Prop := s0.regs 2 &&& 0x7f800000#64 = 0#64

instance (s0 : State) : Decidable (SubA s0) := inferInstanceAs (Decidable (_ = _))
instance (s0 : State) : Decidable (SubB s0) := inferInstanceAs (Decidable (_ = _))

/-- At `e + 18`: with a subnormal `b`, the quotient is normal or overflows. -/
def I18 (s0 s : State) : Prop :=
  tail18 (s.regs 1) (s.regs 2) (s.regs 3) (s.regs 4) (s.regs 5) =
    divsf3Impl (s0.regs 1) (s0.regs 2) ∧ s.regs 5 ≠ 0#64 ∧
  (SubB s0 → (tailE s).msb = false)

/-- At `e + 29`: the cold path, `a` or `b` zero, subnormal, infinite or NaN; the fields
unchanged since the entry. -/
def I29 (s0 s : State) : Prop :=
  s.regs 1 = ex (s0.regs 1) ∧ s.regs 2 = ex (s0.regs 2) ∧
  s.regs 3 = sgn (s0.regs 1) (s0.regs 2) ∧ s.regs 4 = sig (s0.regs 1) ∧
  s.regs 5 = sig (s0.regs 2) ∧ (0x7effffff#64 < ex (s0.regs 1) ∨ 0x7effffff#64 < ex (s0.regs 2))

/-- At `e + 45`: the result `±∞`. -/
def I45 (s0 s : State) : Prop :=
  s.regs 3 ||| 0x7f800000#64 = divsf3Impl (s0.regs 1) (s0.regs 2)

/-- At `e + 81`: both operands finite and nonzero, `|a|` in `r7`, `|b|` in `r6`. -/
def I81 (s0 s : State) : Prop :=
  restA (s.regs 1) (s.regs 4) (s.regs 2) (s.regs 5) (s.regs 7) (s.regs 6) (s.regs 3) =
    divsf3Impl (s0.regs 1) (s0.regs 2) ∧ s.regs 5 ≠ 0#64 ∧
  s.regs 7 = ex (s0.regs 1) + sig (s0.regs 1) ∧ s.regs 6 = ex (s0.regs 2) + sig (s0.regs 2) ∧
  s.regs 1 = ex (s0.regs 1) ∧ 0#64 < s.regs 7 ∧ s.regs 7 < 0x7f800000#64 ∧ 0#64 < s.regs 6

/-- At `e + 101`. -/
def I101 (s0 s : State) : Prop :=
  restB (norm4 (s.regs 4) (s.regs 1)).2 (norm4 (s.regs 4) (s.regs 1)).1 (s.regs 2)
    (s.regs 5) (s.regs 6) (s.regs 3) = divsf3Impl (s0.regs 1) (s0.regs 2) ∧
  StartOk (s.regs 1) ∧ s.regs 0 = 0x800000#64 ∧ s.regs 5 ≠ 0#64 ∧
  s.regs 6 = ex (s0.regs 2) + sig (s0.regs 2) ∧ 0#64 < s.regs 6

/-- At `e + 110`. -/
def I110 (s0 s : State) : Prop :=
  restB (s.regs 1) (s.regs 4) (s.regs 2) (s.regs 5) (s.regs 6) (s.regs 3) =
    divsf3Impl (s0.regs 1) (s0.regs 2) ∧ ExpOk (s.regs 1) ∧ s.regs 0 = 0x800000#64 ∧
  s.regs 5 ≠ 0#64 ∧ s.regs 6 = ex (s0.regs 2) + sig (s0.regs 2) ∧ 0#64 < s.regs 6

/-- At `e + 122`. -/
def I122 (s0 s : State) : Prop :=
  tail17 (s.regs 1) (norm4 (s.regs 5) (s.regs 2)).2 (s.regs 3) (s.regs 4)
    (norm4 (s.regs 5) (s.regs 2)).1 = divsf3Impl (s0.regs 1) (s0.regs 2) ∧
  ExpOk (s.regs 1) ∧ StartOk (s.regs 2) ∧ 0xffff#64 < s.regs 5 ∧ SubB s0

/-- Past the normal-range test, with the overflow test failed, the exponent register is
negative (a zero or subnormal quotient). -/
theorem tiny_msb {e : BitVec 64} (h1 : 0x7effffff#64 < e)
    (h2 : (1#64).slt (e.sshiftRight 23) = false) : e.msb = true := by
  rcases Bool.eq_false_or_eq_true e.msb with h | h
  · exact h
  exfalso
  have hn : e.toNat < 2 ^ 63 := by
    rw [BitVec.msb_eq_decide] at h; simpa using h
  have hi : e.toInt = e.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; simp; omega
  have hs : (e.sshiftRight 23).toInt = e.toInt / 2 ^ 23 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  rw [BitVec.lt_def] at h1
  have : (1#64).slt (e.sshiftRight 23) = true := by
    rw [BitVec.slt_iff_toInt_lt, hs, hi]
    simp only [BitVec.toNat_ofNat] at h1
    have : (1#64).toInt = 1 := rfl
    rw [this]; omega
  rw [h2] at this; exact Bool.false_ne_true this

theorem msb_false_iff (x : BitVec 64) : x.msb = false ↔ x < 0x8000000000000000#64 := by
  rw [BitVec.msb_eq_decide, BitVec.lt_def]; simp

/-- The CUs still needed at `e + 18`: 11 with a subnormal `b` (a normal quotient or an
overflow), else at most 33. Irreducible, and a function of the entry state only, so
that neither the closers nor the kernel unfold it on a symbolic state. -/
@[irreducible] def V18 (s0 _ : State) : Nat := if SubB s0 then 11 else 33

/-- The CUs still needed at `e + 81`: with a subnormal `a`, its search (at most 9 CUs to
`e + 101`), else 3 to `e + 110`. -/
@[irreducible] def V81 (s0 _ : State) : Nat := if SubA s0 then 57 else 42

/-- The CUs still needed at `e + 29`: 12 to `e + 81`, then `V81`. -/
@[irreducible] def V29 (s0 _ : State) : Nat := if SubA s0 then 69 else 54

def ann (e : Nat) : Annot Builtins.Generated.Code.divsf3.prog where
  cuts := [e + 18, e + 29, e + 45, e + 81, e + 101, e + 110, e + 122, e + 136]
  inv j :=
    if j = e + 18 then some I18
    else if j = e + 29 then some I29
    else if j = e + 45 then some I45
    else if j = e + 81 then some I81
    else if j = e + 101 then some I101
    else if j = e + 110 then some I110
    else if j = e + 122 then some I122
    else if j = e + 136 then some fun _ _ => False
    else none
  variant j :=
    if j = e + 18 then some V18
    else if j = e + 29 then some V29
    else if j = e + 45 then some fun _ _ => 4
    else if j = e + 81 then some V81
    else if j = e + 101 then some fun _ _ => 48
    else if j = e + 110 then some fun _ _ => 39
    else if j = e + 122 then some fun _ _ => 24
    else if j = e + 136 then some fun _ _ => 0
    else none

/-- The entry slot (`e` above), short for the obligations' statements: the code alone, from
slot 0 (`Code.divsf3.prog`). -/
scoped notation "e₀" => (0 : Nat)

/-- The code of `__divsf3` is a leaf: it stays in its slots and calls nothing. -/
theorem divsf3_leaf : Builtins.Generated.Code.divsf3.LeafOk := by leaf_ok

end Builtins.Float.Divsf3
