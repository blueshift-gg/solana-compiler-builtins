import Builtins.Float.U32Bits

/-!
# `__floatsidf`: the bytecode's algorithm equals `ofInt32`

`sidfImpl` transcribes `__floatsidf` (`src/float/floatsidf.rs`) as compiled: `y`, the low
half of `r1` sign-extended (`r1 <<= 32`, then `r2 = r1; r2 s>>= 32`). A negative `y` takes
`u32Bits false (-y)` from the exponent base `0xc1d` (the sign bit folded in; LLVM drops
the zero test there, `-y ≠ 0`). Otherwise the first step of the search compares the
zero-extended low half (`r1 >>= 32`, equal to `y` here) and shifts `y`, then the rest of
`u32Bits true` from `0x41d`. `sidfImpl_eq` proves it equal to
`Ieee754.Binary64.ofInt32` of the low half (`u32Bits_val`).
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The bytecode of `__floatsidf`. -/
def sidfImpl (x : BitVec 64) : BitVec 64 :=
  let y := (x <<< 32).sshiftRight 32
  if y.slt 0#64 = true then u32Bits false (-y) 0xc1d
  else if 0xffff#64 < (x <<< 32) >>> 32 then u32S8 true y 0x41d
  else u32S8 true (y <<< 16) 0x40d

/-- `(x << 32) s>> 32` sign-extends the low half. -/
theorem sext32_eq (x : BitVec 64) : (x <<< 32).sshiftRight 32 = (x.setWidth 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_shiftLeft,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : i < 32
  · simp [h, show 32 + i < 64 by omega, show ¬ 64 ≤ i by omega, show ¬ 32 + i < 32 by omega, hi]
  · simp [h, show ¬ 32 + i < 64 by omega, show ¬ 64 ≤ i by omega, hi]

/-- The transcription is the model, on all `2^64` inputs. -/
theorem sidfImpl_eq (x : BitVec 64) : sidfImpl x = ofInt32 (x.setWidth 32) := by
  have hz := zext32_toNat x
  unfold sidfImpl ofInt32 ofInt64
  rw [sext32_eq]
  generalize hi : x.setWidth 32 = i
  have hiN : i.toNat = x.toNat % 2 ^ 32 := by rw [← hi, BitVec.toNat_setWidth]
  have hyI : (i.signExtend 64).toInt = i.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have hyN := BitVec.toNat_signExtend i (v := 64)
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le i.isLt (by decide))] at hyN
  have hmsb := BitVec.msb_eq_decide i
  have hiI := BitVec.toInt_eq_toNat_cond i
  have hlt := i.isLt
  simp only [Nat.reducePow, Nat.reduceSub] at hmsb hiI hyN hlt
  dsimp only
  rw [hyI]
  by_cases hneg : 2 ^ 31 ≤ i.toNat
  · -- negative: `-y`, `|i| = 2^32 - i`
    have hs : (i.signExtend 64).slt 0#64 = true := by
      rw [BitVec.slt_iff_toInt_lt, hyI, hiI]; simp; omega
    have hI : i.toInt < 0 := by rw [hiI]; split <;> omega
    rw [ite_eq_left hs, decide_eq_true hI]
    have hm : i.msb = true := by rw [hmsb]; exact decide_eq_true (by omega)
    rw [hm] at hyN
    simp only [ite_true] at hyN
    have hn : (-(i.signExtend 64)).toNat = 2 ^ 32 - i.toNat := by
      rw [BitVec.toNat_neg, hyN]; omega
    have habs : i.toInt.natAbs = 2 ^ 32 - i.toNat := by rw [hiI]; split <;> omega
    exact (u32Bits_val false true _ _ rfl (by omega) (by omega)).trans (by rw [hn, habs])
  · have hm : i.msb = false := by rw [hmsb]; exact decide_eq_false (by omega)
    rw [hm] at hyN
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hyN
    have hs : ¬ (i.signExtend 64).slt 0#64 = true := by
      rw [BitVec.slt_iff_toInt_lt, hyI, hiI]; simp; omega
    have hI : ¬ i.toInt < 0 := by rw [hiI]; split <;> omega
    have hyz : (i.signExtend 64) = (x <<< 32) >>> 32 := by
      apply BitVec.eq_of_toNat_eq
      rw [hyN, hz, ← hiN]
    have habs : i.toInt.natAbs = i.toNat := by rw [hiI]; split <;> omega
    rw [ite_eq_right hs, decide_eq_false hI, habs, ← hyz]
    have hb : (if 0xffff#64 < i.signExtend 64 then u32S8 true (i.signExtend 64) 0x41d
        else u32S8 true (i.signExtend 64 <<< 16) 0x40d) = u32Bits true (i.signExtend 64) 0x41d := rfl
    rw [hb]
    have hy : (i.signExtend 64).toNat = i.toNat := hyN
    by_cases h0 : i.toNat = 0
    · have : i.signExtend 64 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hy, h0]; rfl)
      rw [this, h0]; exact u32Bits_zero _
    · exact (u32Bits_val true false _ _ rfl (by omega) (by omega)).trans (by rw [hy])

end Builtins.Float
