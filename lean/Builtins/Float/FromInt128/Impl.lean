import Sbpf.VcgenTac

/-!
# The 128-bit integer to float conversions: the transcription

`ftiImpl P E E' lo hi` transcribes `u128_bits::<P, E>` (`src/float/fromi128.rs`) as compiled
into `__floatuntidf` (`P = 52`, `E = 0x43d`) and `__floatuntisf` (`P = 23`, `E = 0xbd`),
with `E' = E + 64`; `__floattidf` and `__floattisf` run it on the magnitude (`ftiAbsLo`,
`ftiAbsHi`) and OR in the sign. The pieces follow the bytecode:

* `ftiSearch C h` (the leading zeros of `h ≠ 0`): `n = 32` and `w = h` if `h >> 32 = 0`,
  else `n = 0` and `w = h >> 32`; then `ftiS16` … `ftiS1`, each comparing `w` with an
  immediate and shifting it, counting `n` (the step by 16 ORs it in). `C n` is the rest.
* `ftiLoK` (`hi = 0`): the tail of `lo << n`, exponent field base `E`.
* `ftiHiK` (`hi ≠ 0`): the tail of the window `ftiWin lo hi n`
  (`hi << n | (lo >> 1) >> (n ^ 63)`, bit 0 set if `lo << n ≠ 0`), base `E'`.
* `ftiTail P top n e`: `((e - n) << P) + (top >> (63 - P))` plus the rounding increment
  from `d = top << (P + 1)` (the dropped bits at the top) and the kept significand.
-/

namespace Builtins.Float

/-- The tail: exponent field, significand, rounding increment. -/
def ftiTail (P : Nat) (top n e : BitVec 64) : BitVec 64 :=
  (e - n) <<< P + top >>> (63 - P) +
    (top <<< (P + 1) - (top <<< (P + 1) >>> 63 &&& (top >>> (63 - P) ^^^ -1#64))) >>> 63

/-- The window of the `hi ≠ 0` path at the shift `n`, with its sticky bit. -/
def ftiWin (lo hi n : BitVec 64) : BitVec 64 :=
  (lo >>> 1 >>> ((n ^^^ 63#64).toNat % 64) ||| hi <<< (n.toNat % 64)) |||
    (if lo <<< (n.toNat % 64) = 0#64 then 0#64 else 1#64)

/-- The rest of the `hi = 0` path once the shift `n` is known. -/
def ftiLoK (P : Nat) (E lo n : BitVec 64) : BitVec 64 := ftiTail P (lo <<< (n.toNat % 64)) n E

/-- The rest of the `hi ≠ 0` path once the shift `n` is known. -/
def ftiHiK (P : Nat) (E lo hi n : BitVec 64) : BitVec 64 := ftiTail P (ftiWin lo hi n) n E

def ftiS1 (C : BitVec 64 → BitVec 64) (w n : BitVec 64) : BitVec 64 :=
  if 0x7fffffff#64 < w then C n else C (n + 1#64)

def ftiS2 (C : BitVec 64 → BitVec 64) (w n : BitVec 64) : BitVec 64 :=
  if 0x3fffffff#64 < w then ftiS1 C w n else ftiS1 C (w <<< 2) (n + 2#64)

def ftiS4 (C : BitVec 64 → BitVec 64) (w n : BitVec 64) : BitVec 64 :=
  if 0xfffffff#64 < w then ftiS2 C w n else ftiS2 C (w <<< 4) (n + 4#64)

def ftiS8 (C : BitVec 64 → BitVec 64) (w n : BitVec 64) : BitVec 64 :=
  if 0xffffff#64 < w then ftiS4 C w n else ftiS4 C (w <<< 8) (n + 8#64)

def ftiS16 (C : BitVec 64 → BitVec 64) (w n : BitVec 64) : BitVec 64 :=
  if 0xffff#64 < w then ftiS8 C w n else ftiS8 C (w <<< 16) (n ||| 16#64)

/-- The leading-zero search of `h`, then `C n`. -/
def ftiSearch (C : BitVec 64 → BitVec 64) (h : BitVec 64) : BitVec 64 :=
  if h >>> 32 = 0#64 then ftiS16 C h 32#64 else ftiS16 C (h >>> 32) 0#64

/-- `u128_bits::<P, E>` on `hi:lo`, as compiled (`E' = E + 64`). -/
def ftiImpl (P : Nat) (E E' lo hi : BitVec 64) : BitVec 64 :=
  if hi = 0#64 then
    if lo = 0#64 then 0#64 else ftiSearch (ftiLoK P E lo) lo
  else ftiSearch (ftiHiK P E' lo hi) hi

/-! ## One stage at a time, in the forms the symbolic run leaves -/

section
variable {C : BitVec 64 → BitVec 64} {w n : BitVec 64}

theorem ftiS16_hi (h : 0xffff#64 < w) : ftiS16 C w n = ftiS8 C w n := by
  rw [ftiS16, ite_eq_left h]
theorem ftiS16_lo (h : w ≤ 0xffff#64) : ftiS16 C w n = ftiS8 C (w <<< 16) (n ||| 16#64) := by
  rw [ftiS16, ite_eq_right (BitVec.not_lt.2 h)]
theorem ftiS8_hi (h : 0xffffff#64 < w) : ftiS8 C w n = ftiS4 C w n := by
  rw [ftiS8, ite_eq_left h]
theorem ftiS8_lo (h : w ≤ 0xffffff#64) : ftiS8 C w n = ftiS4 C (w <<< 8) (n + 8#64) := by
  rw [ftiS8, ite_eq_right (BitVec.not_lt.2 h)]
theorem ftiS4_hi (h : 0xfffffff#64 < w) : ftiS4 C w n = ftiS2 C w n := by
  rw [ftiS4, ite_eq_left h]
theorem ftiS4_lo (h : w ≤ 0xfffffff#64) : ftiS4 C w n = ftiS2 C (w <<< 4) (n + 4#64) := by
  rw [ftiS4, ite_eq_right (BitVec.not_lt.2 h)]
theorem ftiS2_hi (h : 0x3fffffff#64 < w) : ftiS2 C w n = ftiS1 C w n := by
  rw [ftiS2, ite_eq_left h]
theorem ftiS2_lo (h : w ≤ 0x3fffffff#64) : ftiS2 C w n = ftiS1 C (w <<< 2) (n + 2#64) := by
  rw [ftiS2, ite_eq_right (BitVec.not_lt.2 h)]
theorem ftiS1_hi (h : 0x7fffffff#64 < w) : ftiS1 C w n = C n := by
  rw [ftiS1, ite_eq_left h]
theorem ftiS1_lo (h : w ≤ 0x7fffffff#64) : ftiS1 C w n = C (n + 1#64) := by
  rw [ftiS1, ite_eq_right (BitVec.not_lt.2 h)]

end

/-! ## The signed conversions -/

/-- The low half of `|i|` for the `i128` `hi:lo`, as compiled: `-lo` if `hi < 0`. -/
def ftiAbsLo (lo hi : BitVec 64) : BitVec 64 := if (-1#64).slt hi then lo else -lo

/-- The high half of `|i|`: `(lo ≠ 0 ? -1 : 0) - hi` (the borrow) if `hi < 0`. -/
def ftiAbsHi (lo hi : BitVec 64) : BitVec 64 :=
  if (-1#64).slt hi then hi else (if lo = 0#64 then 0#64 else -1#64) - hi

/-- `__floattidf`, as compiled: the magnitude's bits with `hi`'s sign bit ORed in. -/
def ftiSigned64 (lo hi : BitVec 64) : BitVec 64 :=
  ftiImpl 52 0x43d#64 0x47d#64 (ftiAbsLo lo hi) (ftiAbsHi lo hi) ||| (hi &&& 0x8000000000000000#64)

/-- `__floattisf`, as compiled: the magnitude's bits with `hi`'s sign bit, moved to bit 31,
ORed in. -/
def ftiSigned32 (lo hi : BitVec 64) : BitVec 64 :=
  ftiImpl 23 0xbd#64 0xfd#64 (ftiAbsLo lo hi) (ftiAbsHi lo hi) ||| (hi >>> 32 &&& 0x80000000#64)

/-! ## Closing the layer-1 obligations -/

/-- What closes a cut obligation of `__floatuntidf` … `__floattisf` once its paths are
executed: the stage lemmas, then the window and tail unfolded on both sides. -/
macro "fti_close" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [ftiS16_hi, ftiS16_lo, ftiS8_hi, ftiS8_lo, ftiS4_hi, ftiS4_lo, ftiS2_hi,
    ftiS2_lo, ftiS1_hi, ftiS1_lo, ftiLoK, ftiHiK, ftiWin, ftiTail, BitVec.toNat_xor,
    BitVec.toNat_add]))

/-- What closes the signed conversions' obligation from the magnitude's join: `ftiImpl` and
the search's first step unfolded. -/
macro "fti_close_abs" : tactic => `(tactic| (
  all_goals vcgen_split
  all_goals vcgen_destruct
  all_goals vcgen_canon
  all_goals simp_all [ftiImpl, ftiSearch]))

end Builtins.Float
