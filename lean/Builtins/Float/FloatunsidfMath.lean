import Builtins.Float.U32Bits

/-!
# `__floatunsidf`: the bytecode's algorithm equals `ofNat32`

`unsidfImpl` transcribes `__floatunsidf` (`src/float/floatunsidf.rs`): zero-extend the low
half of `r1` (`r1 <<= 32; r1 >>= 32`), then `u32Bits true` from the exponent base `0x41d`
(`Builtins/Float/U32Bits.lean`). `unsidfImpl_eq` proves it equal to
`Ieee754.Binary64.ofNat32` of the low half: `u32Bits_eq` (the binary search normalizes),
`u32Fin_toNat` (the packed bits as a number) and `roundExact_exact` (the model's value of
an exact conversion).
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The bytecode of `__floatunsidf`: zero-extend the low half of `r1`, then `u32Bits`. -/
def unsidfImpl (x : BitVec 64) : BitVec 64 := u32Bits true ((x <<< 32) >>> 32) 0x41d

/-- The transcription is the model, on all `2^64` inputs. -/
theorem unsidfImpl_eq (x : BitVec 64) : unsidfImpl x = ofNat32 (x.setWidth 32) := by
  have hz := zext32_toNat x
  have hset : ((x.setWidth 32).setWidth 64).toNat = x.toNat % 2 ^ 32 := by
    simp only [BitVec.toNat_setWidth]; omega
  unfold unsidfImpl ofNat32 ofNat64
  rw [hset]
  by_cases h0 : x.toNat % 2 ^ 32 = 0
  · have : (x <<< 32) >>> 32 = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz, h0]; rfl)
    rw [this, h0]; exact u32Bits_zero _
  exact (u32Bits_val true false _ _ rfl (by omega) (by omega)).trans (by rw [hz])

end Builtins.Float
