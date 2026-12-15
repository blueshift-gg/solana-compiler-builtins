import Builtins.Float.FixunsdfdiMath

/-!
# Float to 128-bit integer conversions: shared lemmas

The lemmas the proofs of `__fixunsdfti`, `__fixdfti`, `__fixunssfti` and `__fixsfti`
(`Builtins/Float/Fix*ti*.lean`) share: the result is a pair of 64-bit halves `hi ++ lo`,
and on the two-word path the bytecode computes the halves of `w · 2^j` (`1 ≤ j ≤ 64`) for
a 64-bit `w` as `hi = w >> (64 - j)` (arithmetic for a signed `w`) and
`lo = (w << 1) << (j - 1)` (`toi128_shl_zext`, `toi128_shl_sext`).
-/

namespace Builtins.Float

/-- The halves of `w · 2^j`, `w` unsigned: `w >> (64 - j)` and `(w << 1) << (j - 1)`. -/
theorem toi128_shl_zext (w : BitVec 64) (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ 64) :
    (w >>> (64 - j)) ++ ((w <<< 1) <<< (j - 1)) = w.setWidth 128 <<< j := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
    BitVec.getElem_setWidth]
  by_cases h1 : i < 64
  · by_cases h2 : i < j
    · simp [h1, h2]; omega
    · have e : i - (j - 1) - 1 = i - j := by omega
      simp [h1, h2, e, show ¬ i < j - 1 by omega, show ¬ i - (j - 1) < 1 by omega,
        ← BitVec.getLsbD_eq_getElem]
  · have e : 64 - j + (i - 64) = i - j := by omega
    simp [h1, e, show ¬ i < j by omega]

/-- The halves of `w · 2^j`, `w` signed: `w >> (64 - j)` (arithmetic) and
`(w << 1) << (j - 1)`. -/
theorem toi128_shl_sext (w : BitVec 64) (j : Nat) (hj1 : 1 ≤ j) (hj : j ≤ 64) :
    (w.sshiftRight (64 - j)) ++ ((w <<< 1) <<< (j - 1)) = w.signExtend 128 <<< j := by
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_shiftLeft, BitVec.getElem_sshiftRight,
    BitVec.getElem_signExtend]
  by_cases h1 : i < 64
  · by_cases h2 : i < j
    · simp [h1, h2]; omega
    · have e : i - (j - 1) - 1 = i - j := by omega
      simp [h1, h2, e, show ¬ i < j - 1 by omega, show ¬ i - (j - 1) < 1 by omega,
        show i - j < 64 by omega, ← BitVec.getLsbD_eq_getElem]
  · have e : 64 - j + (i - 64) = i - j := by omega
    simp [h1, e, show ¬ i < j by omega]

/-- `w · 2^j` as a number, for `w · 2^j < 2^128`. -/
theorem toi128_zext_shl_toNat (w : BitVec 64) (j : Nat) (h : w.toNat * 2 ^ j < 2 ^ 128) :
    (w.setWidth 128 <<< j).toNat = w.toNat * 2 ^ j := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.lt_trans w.isLt (by decide)), Nat.mod_eq_of_lt h]

/-- `if` on a true condition, as a conditional rewrite for `simp (disch := omega)`. -/
theorem toi128_ite_pos {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- `if` on a false condition, as a conditional rewrite for `simp (disch := omega)`. -/
theorem toi128_ite_neg {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- `k ^ 63 = 63 - k` below 64 (the bytecode's shift amount `63 - k`). -/
theorem toi128_xor63 : ∀ n : Fin 64, n.val ^^^ 63 = 63 - n.val := by decide

/-- A one-word result: `0 ++ r` is `r` as a 128-bit number. -/
theorem toi128_zero_append (r : BitVec 64) : (0 : BitVec 64) ++ r = BitVec.ofNat 128 r.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_or]
  omega

/-- A negated one-word result: `-1 ++ -r` is `-r` as a 128-bit number, for `r ≠ 0`. -/
theorem toi128_neg_append (r : BitVec 64) (h : r.toNat ≠ 0) :
    -1#64 ++ -r = -BitVec.ofNat 128 r.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := r.isLt
  simp only [BitVec.toNat_append, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show r.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show 2 ^ 64 - r.toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ 128 - r.toNat < 2 ^ 128 by omega),
    show (2 ^ 64 - 1 % 2 ^ 64) % 2 ^ 64 = 2 ^ 64 - 1 by decide,
    Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

/-- All ones in both halves is `u128::MAX`. -/
theorem toi128_allOnes : -1#64 ++ -1#64 = BitVec.allOnes 128 := by decide

end Builtins.Float

namespace Builtins.Float

/-- The binary64 significand with the implicit bit on bit 63, as a number: `(x << 11) | 2^63`
is `(2^52 + f) · 2^11` (`f` the fraction; the exponent and sign are shifted out). -/
theorem toi128_m64_toNat (x : BitVec 64) :
    ((x <<< 11) ||| 0x8000000000000000#64).toNat = (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ 11 := by
  have hsh : (x.toNat * 2 ^ 11 % 2 ^ 64) % 2 ^ 63 = x.toNat % 2 ^ 52 * 2 ^ 11 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 63 ∣ 2 ^ 64),
      show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 by decide, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    show 9223372036854775808 % 2 ^ 64 = 2 ^ 63 by decide,
    or_two_pow63 _ (Nat.mod_lt _ (by decide)), hsh]
  omega

/-- `(m << 1)` drops the implicit bit: `x << 12` for `m = (x << 11) | 2^63`. -/
theorem toi128_m64_shl1 (x : BitVec 64) :
    x <<< 12 = ((x <<< 11) ||| 0x8000000000000000#64) <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, toi128_m64_toNat, Nat.shiftLeft_eq,
    Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 52 * 2 ^ 12 by decide, Nat.mul_mod_mul_right]
  have := Nat.mod_lt x.toNat (show 0 < 2 ^ 52 by decide)
  omega

end Builtins.Float
