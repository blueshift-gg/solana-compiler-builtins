import Ieee754.Binary32
import Builtins.Float.Round
import Builtins.Float.CmpSf
import Builtins.Float.CmpLe
import Builtins.Float.Extendsfdf2Math

/-!
# `__truncdfsf2`: the transcription and its meaning (f64 → f32)

`truncdfsf2Impl` transcribes the bytecode of `__truncdfsf2` (`src/float/truncdfsf2.rs`) in
`BitVec 64`. `truncdfsf2Impl_agrees` proves, with no reference to the bytecode, that its value
is zero-extended and that its low half is `Binary32.ofBinary64` of the input, any NaN for a
NaN:

* `rne_add`: rounding to nearest even by addition, `(m + 2^(k-1) - 1 + lsb) / 2^k`, is
  `shiftRightRNE m k` (both the normal path, `k = 29`, and the subnormal one, `k = 926 - E`);
* `roundExact32_normal`, `roundExact32_sub`, `roundExact32_tiny`: `Binary32.roundExact` of a
  binary64 value by the binade of the result (normal or overflowing, subnormal, below half
  the smallest subnormal);
* the bit facts of the bytecode's masks and shifts (`and_two_pow_eq`, `and_mask62`).
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE)

/-- The bytecode of `__truncdfsf2` (`src/float/truncdfsf2.rs`). -/
def truncdfsf2Impl (a : BitVec 64) : BitVec 64 :=
  if a &&& 0x7fffffffffffffff#64 < 0x3810000000000000#64 then
    if a &&& 0x7fffffffffffffff#64 < 0x3690000000000000#64 then
      0#64 ||| ((a >>> 32) &&& 0x80000000#64)
    else
      let r := a &&& 0x7fffffffffffffff#64
      let sig := (r &&& 0x400fffffffffffff#64) ||| 0x10000000000000#64
      let s := 0x39e#64 - (r >>> 52)
      let half := (0xffffffffffffffff#64 <<< ((0x39d#64 - (r >>> 52)).toNat % 64)) ^^^
        0xffffffffffffffff#64
      ((sig + half + ((sig >>> (s.toNat % 64)) &&& 1#64)) >>> (s.toNat % 64)) |||
        ((a >>> 32) &&& 0x80000000#64)
  else if a &&& 0x7fffffffffffffff#64 < 0x47f0000000000000#64 then
    (((a &&& 0x7fffffffffffffff#64) + ((a >>> 29) &&& 1#64) + 0xc80000000fffffff#64) >>> 29) |||
      ((a >>> 32) &&& 0x80000000#64)
  else
    (if 0x7ff0000000000000#64 < a &&& 0x7fffffffffffffff#64 then 0x7fc00000#64
     else 0x7f800000#64) ||| ((a >>> 32) &&& 0x80000000#64)


/-- Round to nearest even by addition: add `2^(k-1) - 1` and the kept lsb, then truncate. -/
theorem rne_add (m k : Nat) (hk : 0 < k) :
    (m + (2 ^ (k - 1) - 1) + m / 2 ^ k % 2) / 2 ^ k = shiftRightRNE m k := by
  rw [Binary64.shiftRightRNE_eq_add m hk]
  have hP : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hm := Nat.div_add_mod m (2 ^ k)
  have hr := Nat.mod_lt m (Nat.two_pow_pos k)
  have hH := Nat.two_pow_pos (k - 1)
  have hq2 := Nat.mod_lt (m / 2 ^ k) (show 0 < 2 by decide)
  generalize m / 2 ^ k = q at *
  generalize m % 2 ^ k = r at *
  subst hm
  rw [show 2 ^ k * q + r + (2 ^ (k - 1) - 1) + q % 2 = (r + (2 ^ (k - 1) - 1) + q % 2) + q * 2 ^ k by
    rw [Nat.mul_comm q]; omega, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  split
  · rw [show (r + (2 ^ (k - 1) - 1) + q % 2) / 2 ^ k = 1 from
      Nat.div_eq_of_lt_le (by omega) (by omega)]; omega
  · rw [Nat.div_eq_of_lt (by omega)]; omega


theorem and_two_pow_eq (n k : Nat) : n &&& 2 ^ k = n / 2 ^ k % 2 * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, show n / 2 ^ k % 2 = n / 2 ^ k % 2 ^ 1 from rfl,
    Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : k = i
  · subst h; simp
  · by_cases h' : k ≤ i
    · simp [h, h', show ¬ i - k < 1 by omega]
    · simp [h, h']

theorem and_mask62 (x : Nat) (h : x < 2 ^ 62) : x &&& 0x400fffffffffffff = x % 2 ^ 52 := by
  have h1 : x &&& 0x400fffffffffffff = (x &&& 0x400fffffffffffff) % 2 ^ 62 := by
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left h)]
  rw [h1, Nat.and_mod_two_pow, Nat.mod_eq_of_lt h,
    show 0x400fffffffffffff % 2 ^ 62 = 2 ^ 52 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem shiftRightRNE_small (m k : Nat) (hk : 0 < k) (h : m < 2 ^ (k - 1)) :
    shiftRightRNE m k = 0 := by
  have hP : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [Binary64.shiftRightRNE_eq_add m hk, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ite_eq_right (by omega)]

/-! ## `Binary32.roundExact` of a binary64 value -/

/-- A binary64 normal `m · 2^(E - 1075)` whose binary32 rounding is normal or overflows
(`897 ≤ E`): the 29 low bits rounded off, a carry rolling into the exponent field. -/
theorem roundExact32_normal (s : Bool) (m E : Nat) (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53)
    (hE : 897 ≤ E) :
    Binary32.roundExact s m ((E : Int) - 1075) =
      if 255 * 2 ^ 23 ≤ (E - 897) * 2 ^ 23 + shiftRightRNE m 29 then Binary32.infBits s
      else BitVec.ofNat 32 (Binary32.signBit s + ((E - 897) * 2 ^ 23 + shiftRightRNE m 29)) := by
  have hm : m ≠ 0 := by omega
  have hlog : Nat.log2 m = 52 := Binary64.log2_eq_of_bounds h1 h2
  have lo : 2 ^ 23 ≤ m / 2 ^ 29 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
  have hi : m / 2 ^ 29 < 2 ^ 24 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  have r1 := Binary64.shiftRightRNE_ge m 29
  have r2 := Binary64.shiftRightRNE_le m 29
  unfold Binary32.roundExact
  rw [ite_eq_right hm, hlog]
  have hq : Binary32.quantum (((52 : Nat) : Int) + ((E : Int) - 1075)) = (E : Int) - 1046 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((E : Int) - 1046 ≤ (E : Int) - 1075) by omega),
    show ((E : Int) - 1046 - ((E : Int) - 1075)).toNat = 29 by omega]
  generalize shiftRightRNE m 29 = r at r1 r2 ⊢
  unfold Binary32.pack
  by_cases hc : r = 2 ^ 24
  · subst hc
    simp only [↓reduceIte, show ¬ (2 ^ 23 : Nat) < 2 ^ 23 from Nat.lt_irrefl _]
    by_cases ho : (255 : Int) ≤ (E : Int) - 1046 + 1 + 150
    · rw [ite_eq_left ho, ite_eq_left (by omega)]
    · rw [ite_eq_right ho, ite_eq_right (by omega)]
      exact congrArg (BitVec.ofNat 32) (by omega)
  · rw [ite_eq_right hc, ite_eq_right (by omega)]
    by_cases ho : (255 : Int) ≤ (E : Int) - 1046 + 150
    · rw [ite_eq_left ho, ite_eq_left (by omega)]
    · rw [ite_eq_right ho, ite_eq_right (by omega)]
      exact congrArg (BitVec.ofNat 32) (by omega)

/-- A binary64 normal `m · 2^(E - 1075)` whose binary32 rounding is subnormal or zero
(`E ≤ 896`): `926 - E` low bits rounded off (a carry gives `MIN_POSITIVE`). -/
theorem roundExact32_sub (s : Bool) (m E : Nat) (h1 : 2 ^ 52 ≤ m) (h2 : m < 2 ^ 53)
    (hE : E ≤ 896) :
    Binary32.roundExact s m ((E : Int) - 1075) =
      BitVec.ofNat 32 (Binary32.signBit s + shiftRightRNE m (926 - E)) := by
  have hm : m ≠ 0 := by omega
  have hlog : Nat.log2 m = 52 := Binary64.log2_eq_of_bounds h1 h2
  have hP : 2 ^ (926 - E) = 2 ^ 30 * 2 ^ (896 - E) := by rw [← Nat.pow_add]; congr 1; omega
  have hi : m / 2 ^ (926 - E) < 2 ^ 23 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hP]
    have := Nat.one_le_two_pow (n := 896 - E)
    have : 2 ^ 23 * (2 ^ 30 * 2 ^ (896 - E)) = 2 ^ 53 * 2 ^ (896 - E) := by
      rw [← Nat.mul_assoc]
    rw [this]
    exact Nat.lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have r2 := Binary64.shiftRightRNE_le m (926 - E)
  unfold Binary32.roundExact
  rw [ite_eq_right hm, hlog]
  have hq : Binary32.quantum (((52 : Nat) : Int) + ((E : Int) - 1075)) = -149 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((-149 : Int) ≤ (E : Int) - 1075) by omega),
    show ((-149 : Int) - ((E : Int) - 1075)).toNat = 926 - E by omega]
  generalize shiftRightRNE m (926 - E) = r at r2 ⊢
  rw [ite_eq_right (by omega)]
  unfold Binary32.pack
  by_cases hc : r < 2 ^ 23
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]
    exact congrArg (BitVec.ofNat 32) (by omega)

/-- A binary64 subnormal `f · 2^-1074` rounds to `±0` in binary32. -/
theorem roundExact32_tiny (s : Bool) (f : Nat) (h1 : 0 < f) (h2 : f < 2 ^ 52) :
    Binary32.roundExact s f (-1074) = Binary32.zeroBits s := by
  have hf : f ≠ 0 := by omega
  have hlog : Nat.log2 f < 52 := (Nat.log2_lt hf).2 h2
  unfold Binary32.roundExact
  rw [ite_eq_right hf]
  have hq : Binary32.quantum ((Nat.log2 f : Int) + -1074) = -149 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((-149 : Int) ≤ -1074) by omega),
    show ((-149 : Int) - -1074).toNat = 925 by omega,
    shiftRightRNE_small f 925 (by decide) (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right
      (by decide) (by decide))), ite_eq_right (by decide)]
  unfold Binary32.pack Binary32.zeroBits
  rw [ite_eq_left (by decide)]
  rfl

/-! ## The decoded f64 -/

section decode64
variable (x : Binary64.Bits)

theorem decode64_nan (h : 0x7ff0000000000000 < x.toNat % 2 ^ 63) : Binary64.decode x = .nan := by
  have := x.isLt
  unfold Binary64.decode Binary64.biasedExp Binary64.fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]

theorem decode64_inf (h : x.toNat % 2 ^ 63 = 0x7ff0000000000000) :
    Binary64.decode x = .inf (Binary64.sign x) := by
  have := x.isLt
  unfold Binary64.decode Binary64.biasedExp Binary64.fraction
  simp only
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]

theorem decode64_zero (h : x.toNat % 2 ^ 63 = 0) : Binary64.decode x = .zero (Binary64.sign x) := by
  have := x.isLt
  unfold Binary64.decode Binary64.biasedExp Binary64.fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]

theorem decode64_sub (h1 : 0 < x.toNat % 2 ^ 63) (h2 : x.toNat % 2 ^ 63 < 2 ^ 52) :
    Binary64.decode x = .finite (Binary64.sign x) (x.toNat % 2 ^ 63) (-1074) := by
  have := x.isLt
  unfold Binary64.decode Binary64.biasedExp Binary64.fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  congr 1; omega

theorem decode64_normal (h1 : 2 ^ 52 ≤ x.toNat % 2 ^ 63)
    (h2 : x.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    Binary64.decode x = .finite (Binary64.sign x) (2 ^ 52 + x.toNat % 2 ^ 63 % 2 ^ 52)
      ((x.toNat % 2 ^ 63 / 2 ^ 52 : Nat) - 1075) := by
  have := x.isLt
  unfold Binary64.decode Binary64.biasedExp Binary64.fraction
  simp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 2
  · omega
  · omega

end decode64

/-! ## `truncdfsf2Impl` is `ofBinary64` -/

theorem toNat_or_bit31 (v t : BitVec 64) (c : Nat) (hv : v.toNat < 2 ^ 31)
    (ht : t.toNat = c * 2 ^ 31) : (v ||| t).toNat = v.toNat + c * 2 ^ 31 := by
  rw [BitVec.toNat_or, ht, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hv]
  omega

theorem agrees32_of_toNat (e r : Binary32.Bits) (he : e.toNat % 2 ^ 31 ≤ 0x7f800000)
    (h : r.toNat = e.toNat) : Binary32.AgreesNaN e r := by
  unfold Binary32.AgreesNaN
  rw [ite_eq_right (by rw [isNaNSf_iff_bits]; omega)]
  exact BitVec.eq_of_toNat_eq h

/-- A finite or infinite binary32 result `signBit s + v` (`v ≤ 255 · 2^23`, the bits below
the sign) agrees with a register of the same bits. -/
theorem agrees32_val (s : Bool) (v : Nat) (hv : v ≤ 255 * 2 ^ 23) (r : Binary32.Bits)
    (hr : r.toNat = v + Binary32.signBit s) :
    Binary32.AgreesNaN (BitVec.ofNat 32 (Binary32.signBit s + v)) r := by
  apply agrees32_of_toNat
  · rw [BitVec.toNat_ofNat]; cases s <;> simp only [Binary32.signBit] <;> simp <;> omega
  · rw [hr, BitVec.toNat_ofNat]; cases s <;> simp only [Binary32.signBit] <;> simp <;> omega

theorem signBit32_sign (a : BitVec 64) :
    Binary32.signBit (Binary64.sign a) = a.toNat / 2 ^ 63 * 2 ^ 31 := by
  have := a.isLt
  unfold Binary32.signBit Binary64.sign
  by_cases h : 2 ^ 63 ≤ a.toNat
  · simp only [h, decide_true, ite_true]; omega
  · simp only [h, decide_false]; simp; omega

/-- The register `r` holds the zero-extended binary32 bits `v` (below the sign) under the
sign of `a`. -/
theorem truncOk (a r : BitVec 64) (v : Nat) (hv : v < 2 ^ 31)
    (hr : r.toNat = v + a.toNat / 2 ^ 63 * 2 ^ 31) :
    r.toNat < 2 ^ 32 ∧ (f32Arg r).toNat = v + a.toNat / 2 ^ 63 * 2 ^ 31 := by
  have := a.isLt
  refine ⟨by omega, ?_⟩
  rw [toNat_f32Arg, hr]; omega

/-- Layer 2: the transcription of `__truncdfsf2` is zero-extended, and its low half is the
rounding `Binary32.ofBinary64` of the input, any NaN for a NaN. -/
theorem truncdfsf2Impl_agrees (a : BitVec 64) :
    (truncdfsf2Impl a).toNat < 2 ^ 32 ∧
      Binary32.AgreesNaN (Binary32.ofBinary64 a) (f32Arg (truncdfsf2Impl a)) := by
  have hA := a.isLt
  have habs : (a &&& 0x7fffffffffffffff#64).toNat = a.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hsgn : ((a >>> 32) &&& 0x80000000#64).toNat = a.toNat / 2 ^ 63 * 2 ^ 31 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (0x80000000#64).toNat = 2 ^ 31 from rfl,
      and_two_pow_eq, Nat.shiftRight_eq_div_pow]
    omega
  have hsb := signBit32_sign a
  have hS : a.toNat / 2 ^ 63 ≤ 1 := by omega
  -- `v ||| sign`, for `v < 2^31`.
  have fin : ∀ v : BitVec 64, v.toNat < 2 ^ 31 →
      (v ||| ((a >>> 32) &&& 0x80000000#64)).toNat < 2 ^ 32 ∧
      (f32Arg (v ||| ((a >>> 32) &&& 0x80000000#64))).toNat =
        v.toNat + a.toNat / 2 ^ 63 * 2 ^ 31 := fun v hv =>
    truncOk a _ v.toNat hv (toNat_or_bit31 v _ _ hv hsgn)
  unfold truncdfsf2Impl Binary32.ofBinary64
  simp only [BitVec.lt_def, habs, show (0x3810000000000000#64).toNat = 0x3810000000000000 from rfl,
    show (0x3690000000000000#64).toNat = 0x3690000000000000 from rfl,
    show (0x47f0000000000000#64).toNat = 0x47f0000000000000 from rfl,
    show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]
  by_cases c1 : a.toNat % 2 ^ 63 < 0x3810000000000000
  · rw [ite_eq_left c1]
    by_cases c2 : a.toNat % 2 ^ 63 < 0x3690000000000000
    · -- Below `2^-150`: `±0`.
      rw [ite_eq_left c2]
      obtain ⟨h1, h2⟩ := fin 0#64 (by decide)
      refine ⟨h1, ?_⟩
      have hz : Binary32.AgreesNaN (Binary32.zeroBits (Binary64.sign a))
          (f32Arg (0#64 ||| ((a >>> 32) &&& 0x80000000#64))) := by
        apply agrees32_of_toNat
        · unfold Binary32.zeroBits; rw [BitVec.toNat_ofNat]; unfold Binary32.signBit; split <;> omega
        · unfold Binary32.zeroBits; rw [h2, BitVec.toNat_ofNat, hsb]; simp; omega
      by_cases z0 : a.toNat % 2 ^ 63 = 0
      · rw [decode64_zero _ z0]; exact hz
      by_cases z1 : a.toNat % 2 ^ 63 < 2 ^ 52
      · rw [decode64_sub _ (by omega) z1]
        simp only
        rw [roundExact32_tiny _ _ (by omega) z1]; exact hz
      · rw [decode64_normal _ (by omega) (by omega)]
        simp only
        rw [roundExact32_sub _ _ _ (by omega) (by omega) (by omega),
          shiftRightRNE_small _ _ (by omega) (by
            have : 2 ^ 53 ≤ 2 ^ (926 - a.toNat % 2 ^ 63 / 2 ^ 52 - 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            omega)]
        unfold Binary32.zeroBits at hz
        simpa using hz
    · -- A subnormal f32 (or a carry to `MIN_POSITIVE`): `873 ≤ E ≤ 896`.
      rw [ite_eq_right c2]
      have hE : (a &&& 0x7fffffffffffffff#64) >>> 52 = BitVec.ofNat 64 (a.toNat % 2 ^ 63 / 2 ^ 52) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, habs, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
      rw [hE]
      generalize hEn : a.toNat % 2 ^ 63 / 2 ^ 52 = E
      have hE1 : 873 ≤ E := by omega
      have hE2 : E ≤ 896 := by omega
      have hsig : ((a &&& 0x7fffffffffffffff#64 &&& 0x400fffffffffffff#64) |||
          0x10000000000000#64).toNat = 2 ^ 52 + a.toNat % 2 ^ 63 % 2 ^ 52 := by
        rw [BitVec.toNat_or, BitVec.toNat_and, habs,
          show (0x400fffffffffffff#64).toNat = 0x400fffffffffffff from rfl,
          and_mask62 _ (by omega), show (0x10000000000000#64).toNat = 2 ^ 52 * 1 from rfl,
          Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
      generalize (a &&& 0x7fffffffffffffff#64 &&& 0x400fffffffffffff#64) |||
        0x10000000000000#64 = sig at hsig
      generalize hm : 2 ^ 52 + a.toNat % 2 ^ 63 % 2 ^ 52 = m at hsig
      have hm1 : 2 ^ 52 ≤ m := by omega
      have hm2 : m < 2 ^ 53 := by omega
      have hs : (0x39e#64 - BitVec.ofNat 64 E).toNat % 64 = 926 - E := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [show (0x39e#64).toNat = 926 from rfl]
        omega
      have hs1 : (0x39d#64 - BitVec.ofNat 64 E).toNat % 64 = 925 - E := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [show (0x39d#64).toNat = 925 from rfl]
        omega
      rw [hs, hs1]
      have hP := Nat.two_pow_pos (925 - E)
      have hPle : 2 ^ (925 - E) ≤ 2 ^ 52 := Nat.pow_le_pow_right (by decide) (by omega)
      have hhalf : ((0xffffffffffffffff#64 <<< (925 - E)) ^^^ 0xffffffffffffffff#64).toNat =
          2 ^ (925 - E) - 1 := by
        rw [show (0xffffffffffffffff#64) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes,
          BitVec.toNat_not, BitVec.toNat_shiftLeft, BitVec.toNat_allOnes, Nat.shiftLeft_eq]
        omega
      have hlsb : ((sig >>> (926 - E)) &&& 1#64).toNat = m / 2 ^ (926 - E) % 2 := by
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hsig, Nat.shiftRight_eq_div_pow,
          show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have hl2 : m / 2 ^ (926 - E) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hsum : (sig + ((0xffffffffffffffff#64 <<< (925 - E)) ^^^ 0xffffffffffffffff#64) +
          ((sig >>> (926 - E)) &&& 1#64)).toNat =
          m + (2 ^ (926 - E - 1) - 1) + m / 2 ^ (926 - E) % 2 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, hsig, hhalf, hlsb,
          show 926 - E - 1 = 925 - E by omega]
        omega
      have hval : ((sig + ((0xffffffffffffffff#64 <<< (925 - E)) ^^^ 0xffffffffffffffff#64) +
          ((sig >>> (926 - E)) &&& 1#64)) >>> (926 - E)).toNat = shiftRightRNE m (926 - E) := by
        rw [BitVec.toNat_ushiftRight, hsum, Nat.shiftRight_eq_div_pow, rne_add m _ (by omega)]
      have hr2 := Binary64.shiftRightRNE_le m (926 - E)
      have hdiv : m / 2 ^ (926 - E) < 2 ^ 23 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
        have : 2 ^ 23 * 2 ^ (926 - E) = 2 ^ (949 - E) := by
          rw [← Nat.pow_add, show 23 + (926 - E) = 949 - E by omega]
        rw [this]
        exact Nat.lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨h1, h2⟩ := fin _ (by rw [hval]; omega)
      refine ⟨h1, ?_⟩
      rw [decode64_normal _ (by omega) (by omega)]
      simp only
      rw [hEn, hm, roundExact32_sub _ _ _ hm1 hm2 hE2]
      apply agrees32_of_toNat
      · rw [BitVec.toNat_ofNat]; unfold Binary32.signBit; split <;> omega
      · rw [h2, hval, BitVec.toNat_ofNat, hsb]; omega
  · rw [ite_eq_right c1]
    by_cases c3 : a.toNat % 2 ^ 63 < 0x47f0000000000000
    · -- A normal f32, or a rounding carry to `±∞`: `897 ≤ E ≤ 1150`.
      rw [ite_eq_left c3]
      have hlsb : ((a >>> 29) &&& 1#64).toNat = a.toNat / 2 ^ 29 % 2 := by
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
      have hsum : ((a &&& 0x7fffffffffffffff#64) + ((a >>> 29) &&& 1#64) +
          0xc80000000fffffff#64).toNat =
          (a.toNat % 2 ^ 63 + a.toNat / 2 ^ 29 % 2 + 0xc80000000fffffff) % 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, habs, hlsb,
          show (0xc80000000fffffff#64).toNat = 0xc80000000fffffff from rfl]
        omega
      have hlsb' : a.toNat / 2 ^ 29 % 2 = (2 ^ 52 + a.toNat % 2 ^ 63 % 2 ^ 52) / 2 ^ 29 % 2 := by
        omega
      generalize hm : 2 ^ 52 + a.toNat % 2 ^ 63 % 2 ^ 52 = m at hlsb'
      have hr := rne_add m 29 (by decide)
      rw [show 2 ^ (29 - 1) - 1 = 2 ^ 28 - 1 from rfl] at hr
      have r1 := Binary64.shiftRightRNE_ge m 29
      have r2 := Binary64.shiftRightRNE_le m 29
      obtain ⟨r, hrdef⟩ : ∃ r, shiftRightRNE m 29 = r := ⟨_, rfl⟩
      rw [hrdef] at hr r1 r2
      have hval : (((a &&& 0x7fffffffffffffff#64) + ((a >>> 29) &&& 1#64) +
          0xc80000000fffffff#64) >>> 29).toNat =
          (a.toNat % 2 ^ 63 / 2 ^ 52 - 897) * 2 ^ 23 + r := by
        rw [BitVec.toNat_ushiftRight, hsum, Nat.shiftRight_eq_div_pow]
        omega
      obtain ⟨h1, h2⟩ := fin _ (by rw [hval]; omega)
      refine ⟨h1, ?_⟩
      rw [decode64_normal _ (by omega) (by omega)]
      simp only
      rw [hm, roundExact32_normal _ _ _ (by omega) (by omega) (by omega), hrdef]
      have hE : a.toNat % 2 ^ 63 / 2 ^ 52 - 897 ≤ 253 := by omega
      have hrm : r ≤ 2 ^ 24 := by omega
      generalize a.toNat % 2 ^ 63 / 2 ^ 52 - 897 = E at hE hval ⊢
      split
      · unfold Binary32.infBits
        exact agrees32_val _ _ (by omega) _ (by rw [h2, hval, hsb]; omega)
      · exact agrees32_val _ _ (by omega) _ (by rw [h2, hval, hsb])
    · -- `±∞`, or a NaN.
      rw [ite_eq_right c3]
      by_cases n1 : 0x7ff0000000000000 < a.toNat % 2 ^ 63
      · rw [ite_eq_left n1, decode64_nan _ n1]
        obtain ⟨h1, h2⟩ := fin 0x7fc00000#64 (by decide)
        refine ⟨h1, ?_⟩
        unfold Binary32.AgreesNaN
        rw [ite_eq_left (by decide), isNaNSf_iff_bits, h2,
          show (0x7fc00000#64).toNat = 0x7fc00000 from rfl]
        omega
      · rw [ite_eq_right n1]
        obtain ⟨h1, h2⟩ := fin 0x7f800000#64 (by decide)
        refine ⟨h1, ?_⟩
        have hinf : Binary32.AgreesNaN (Binary32.infBits (Binary64.sign a))
            (f32Arg (0x7f800000#64 ||| ((a >>> 32) &&& 0x80000000#64))) := by
          unfold Binary32.infBits
          exact agrees32_val _ _ (by omega) _ (by rw [h2, hsb]; rfl)
        by_cases n2 : a.toNat % 2 ^ 63 = 0x7ff0000000000000
        · rw [decode64_inf _ n2]; exact hinf
        · rw [decode64_normal _ (by omega) (by omega)]
          simp only
          have r1 := Binary64.shiftRightRNE_ge (2 ^ 52 + a.toNat % 2 ^ 63 % 2 ^ 52) 29
          rw [roundExact32_normal _ _ _ (by omega) (by omega) (by omega), ite_eq_left (by omega)]
          exact hinf

end Builtins.Float
