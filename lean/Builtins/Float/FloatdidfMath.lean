import Builtins.Float.U32Bits

/-!
# `__floatdidf`: the bytecode's algorithm equals `ofInt64`

`didfImpl` transcribes `__floatdidf` (`src/float/floatdidf.rs`) as compiled (see
`Builtins/Float/Floatdidf.lean`): the sign test and negation, then `didfAbs` on `|i|`
and the sign `0` or `0x800`: `u32Bits` below `2^32`, else the search `dS4` … `dS1` on the
high word and `dTail`. `didfImpl_eq` proves it equal to `Ieee754.Binary64.ofInt64`:

* `didfAbs_val`: below `2^32`, `u32Bits_val`; above, the search ends with the shift
  `n = 63 - log2 |i|` (`d_step`, `dS4_eq`, `dS1_eq`), and `dTail_val` matches the rounding
  with `roundExact_normal` (`P = 62`) through `round_add_eq`.
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The end of the large path: `t = a << n` (top bit on bit 63), halved (exact), rounded to
nearest even (`+ lsb + 0x1ff`, `>> 10`), plus the exponent field
`((sg | 0x43d) - n) << 52`. -/
def dTail (a n sg : BitVec 64) : BitVec 64 :=
  ((a <<< (n.toNat % 64)) >>> 1 + ((a <<< (n.toNat % 64)) >>> 11 &&& 1#64) + 0x1ff#64) >>> 10 +
    ((sg ||| 0x43d#64) - n) <<< 52

/-- The last step of the high word's search (only the count changes). -/
def dS1 (a h n sg : BitVec 64) : BitVec 64 :=
  if 0x7fffffff#64 < h then dTail a n sg else dTail a (n + 1#64) sg

def dS2 (a h n sg : BitVec 64) : BitVec 64 :=
  if 0x3fffffff#64 < h then dS1 a h n sg else dS1 a (h <<< 2) (n + 2#64) sg

def dS4 (a h n sg : BitVec 64) : BitVec 64 :=
  if 0xfffffff#64 < h then dS2 a h n sg else dS2 a (h <<< 4) (n + 4#64) sg

/-- `|i|` in `a`, the sign as `0` or `0x800` in `sg`: below `2^32` the exact path
(`u32Bits`, its first step as compiled), else the search on the high word `h = a >> 32`
(its first step compares `a` with `2^48`) and `dTail`. -/
def didfAbs (a sg : BitVec 64) : BitVec 64 :=
  if a >>> 32 = 0#64 then
    if 0xffff#64 < a then u32S8 true a (sg ||| 0x41d#64)
    else u32S8 true (a <<< 16) (sg ||| 0x40d#64)
  else if a < 0x1000000000000#64 then
    if 0xffffff#64 < (a >>> 32) <<< 16 then dS4 a ((a >>> 32) <<< 16) 16#64 sg
    else dS4 a ((a >>> 32) <<< 24) 24#64 sg
  else
    if 0xffffff#64 < a >>> 32 then dS4 a (a >>> 32) 0#64 sg
    else dS4 a ((a >>> 32) <<< 8) 8#64 sg

/-! ## One stage at a time, in the forms the symbolic run leaves -/

theorem dS4_hi {a h n sg : BitVec 64} (hc : 0xfffffff#64 < h) : dS4 a h n sg = dS2 a h n sg := by
  rw [dS4, ite_eq_left_of_eq_true _ _ (eq_true hc)]
theorem dS4_lo {a h n sg : BitVec 64} (hc : h ≤ 0xfffffff#64) :
    dS4 a h n sg = dS2 a (h <<< 4) (n + 4#64) sg := by
  rw [dS4, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 hc))]
theorem dS2_hi {a h n sg : BitVec 64} (hc : 0x3fffffff#64 < h) : dS2 a h n sg = dS1 a h n sg := by
  rw [dS2, ite_eq_left_of_eq_true _ _ (eq_true hc)]
theorem dS2_lo {a h n sg : BitVec 64} (hc : h ≤ 0x3fffffff#64) :
    dS2 a h n sg = dS1 a (h <<< 2) (n + 2#64) sg := by
  rw [dS2, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 hc))]
theorem dS1_hi {a h n sg : BitVec 64} (hc : 0x7fffffff#64 < h) :
    dS1 a h n sg = (a <<< (n.toNat % 64) >>> 1 + (a <<< (n.toNat % 64) >>> 11 &&& 1#64) +
      511#64) >>> 10 + ((sg ||| 1085#64) - n) <<< 52 := by
  rw [dS1, ite_eq_left_of_eq_true _ _ (eq_true hc), dTail]
theorem dS1_lo {a h n sg : BitVec 64} (hc : h ≤ 0x7fffffff#64) :
    dS1 a h n sg = (a <<< ((n.toNat + 1) % 64) >>> 1 + (a <<< ((n.toNat + 1) % 64) >>> 11 &&& 1#64) +
      511#64) >>> 10 + ((sg ||| 1085#64) - (n + 1#64)) <<< 52 := by
  rw [dS1, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 hc)), dTail]
  have : (n + 1#64).toNat % 64 = (n.toNat + 1) % 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [this]

/-- The bytecode of `__floatdidf`. -/
def didfImpl (x : BitVec 64) : BitVec 64 :=
  if x.slt 0#64 = true then didfAbs (-x) 0x800#64 else didfAbs x 0#64

/-! ## The large path normalizes and rounds -/

/-- The rounding of the large path is round to nearest, ties to even, of `N / 2^10`: adding
`0x1ff` and the kept significand's lowest bit carries into bit 10 exactly when the dropped
bits exceed half, or equal it with an odd significand. -/
theorem round_add_eq (N : Nat) :
    (N + N / 2 ^ 10 % 2 + 511) / 2 ^ 10 = shiftRightRNE N 10 := by
  rw [shiftRightRNE_eq_add N (by decide)]
  have hd := Nat.div_add_mod N (2 ^ 10)
  have hr : N % 2 ^ 10 < 2 ^ 10 := Nat.mod_lt _ (by decide)
  have hb : N / 2 ^ 10 % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize N / 2 ^ 10 = q at hd hb ⊢
  generalize N % 2 ^ 10 = r at hd hr ⊢
  subst hd
  simp only [Nat.reducePow, Nat.reduceSub] at hr hb ⊢
  have hq2 := Nat.div_add_mod q 2
  generalize q % 2 = b at hb hq2 ⊢
  split <;> omega

/-- `dTail` at the normalizing shift `n = 63 - log2 a`, for `2^32 ≤ a ≤ 2^63`: the model's
`roundExact` of `±a`, the sign given by `sg` (`0` or `0x800`). -/
theorem dTail_val (s : Bool) (a sg : BitVec 64) (hsg : sg = if s then 0x800#64 else 0#64)
    (h1 : 2 ^ 32 ≤ a.toNat) (h2 : a.toNat ≤ 2 ^ 63) :
    dTail a (BitVec.ofNat 64 (63 - Nat.log2 a.toNat)) sg = roundExact s a.toNat 0 := by
  have ha0 : a.toNat ≠ 0 := by omega
  obtain ⟨hlo, hhi⟩ := log2_bounds ha0
  have hL1 : 32 ≤ Nat.log2 a.toNat := (Nat.le_log2 ha0).2 h1
  have hL2 : Nat.log2 a.toNat < 64 := (Nat.log2_lt ha0).2 (by omega)
  generalize hLd : Nat.log2 a.toNat = L at hlo hhi hL1 hL2
  generalize hA : a.toNat = A at h1 h2 ha0 hlo hhi
  have hn : (BitVec.ofNat 64 (63 - L)).toNat = 63 - L := by
    rw [BitVec.toNat_ofNat]; omega
  -- `t = a << n`, in `[2^63, 2^64)`, even
  have hpow : 2 ^ L * 2 ^ (63 - L) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
  have hpow1 : 2 ^ (L + 1) * 2 ^ (63 - L) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have ht1 : 2 ^ 63 ≤ A * 2 ^ (63 - L) := hpow ▸ Nat.mul_le_mul_right _ hlo
  have ht2 : A * 2 ^ (63 - L) < 2 ^ 64 := hpow1 ▸ Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
  have ht : (a <<< ((BitVec.ofNat 64 (63 - L)).toNat % 64)).toNat = A * 2 ^ (63 - L) := by
    rw [hn, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hA, Nat.mod_eq_of_lt (by omega : 63 - L < 64),
      Nat.mod_eq_of_lt ht2]
  -- `N = t / 2 = A · 2^(62 - L)` (or `2^62` for `A = 2^63`), with `2 N = t`
  have hev : A * 2 ^ (63 - L) % 2 = 0 := by
    by_cases hL : L = 63
    · subst hL; have : A = 2 ^ 63 := by omega
      subst this; decide
    · rw [show 63 - L = (62 - L) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]; simp
  generalize hT : A * 2 ^ (63 - L) = T at ht1 ht2 ht hev
  unfold dTail
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ht, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_sub, BitVec.toNat_or, hn]
  have hsgN : sg.toNat = if s then 2048 else 0 := by subst hsg; cases s <;> rfl
  have hor : (sg.toNat ||| (1085#64).toNat) = (if s then 2048 else 0) + 1085 := by
    rw [hsgN]; cases s <;> decide
  rw [hor]
  simp only [Nat.reducePow, BitVec.toNat_ofNat, Nat.reduceMod] at ht1 ht2 ⊢
  rw [Nat.and_one_is_mod]
  -- the model's side
  have hmodel : roundExact s A 0 = BitVec.ofNat 64 (signBit s + ((L + 1022) * 2 ^ 52 +
      shiftRightRNE (T / 2) 10)) := by
    have hN1 : 2 ^ 62 ≤ T / 2 := by omega
    have hN2 : T / 2 < 2 ^ (62 + 1) := by omega
    by_cases hL : L = 63
    · subst hL
      have hA' : A = 2 ^ 63 := by omega
      have hT' : T = 2 ^ 63 := by rw [← hT, hA']
      rw [hA', hT']
      cases s <;> decide
    · have hT2 : T / 2 = A * 2 ^ (62 - L) := by
        rw [← hT, show 63 - L = (62 - L) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by decide)]
      rw [← roundExact_mul_pow s A 0 (62 - L), ← hT2,
        roundExact_normal s (P := 62) _ (by decide) hN1 hN2 (by omega)]
      have hB : ((0 : Int) - ((62 - L : Nat) : Int) + ((62 : Nat) : Int) + 1022).toNat = L + 1022 := by
        omega
      rw [hB]
      have hb := shiftRightRNE_le (T / 2) 10
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [Nat.reducePow, Nat.reduceSub]; omega))]
  rw [hmodel, BitVec.toNat_ofNat, ← round_add_eq]
  have hq : T / 2 / 2 ^ 10 % 2 = T / 2048 % 2 := by omega
  have hm := shiftRightRNE_le (T / 2) 10
  rw [← round_add_eq] at hm
  have hM : ((T / 2 + T / 2048 % 2) % 18446744073709551616 + 511) % 18446744073709551616 / 1024 =
      (T / 2 + T / 2 / 2 ^ 10 % 2 + 511) / 2 ^ 10 := by
    rw [hq]; omega
  rw [hM]
  have hMb : (T / 2 + T / 2 / 2 ^ 10 % 2 + 511) / 2 ^ 10 ≤ 2 ^ 53 := by omega
  generalize (T / 2 + T / 2 / 2 ^ 10 % 2 + 511) / 2 ^ 10 = M at hMb ⊢
  cases s
  · have hE : (18446744073709551616 - (63 - L) + (0 + 1085)) % 18446744073709551616 * 4503599627370496 %
        18446744073709551616 = (L + 1022) * 2 ^ 52 := by
      rw [show (18446744073709551616 - (63 - L) + (0 + 1085)) % 18446744073709551616 = L + 1022 by
        omega]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [signBit, Bool.false_eq_true, ite_false, hE]
    omega
  · have hE : (18446744073709551616 - (63 - L) + (2048 + 1085)) % 18446744073709551616 * 4503599627370496 %
        18446744073709551616 = 2 ^ 63 + (L + 1022) * 2 ^ 52 := by
      rw [show (18446744073709551616 - (63 - L) + (2048 + 1085)) % 18446744073709551616 =
        2048 + (L + 1022) by omega, Nat.add_mul]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [signBit, ite_true, hE]
    omega

/-- One step of the high word's search: below `2^t` (`t + k = 32`), shift `h` by `k` and
count `k`. The invariant: `h = H · 2^n` for the high word `H ≥ 1` of `|i|`. -/
theorem d_step {S : BitVec 64 → BitVec 64 → BitVec 64} {R : BitVec 64} {H k t : Nat}
    (htk : t + k = 32) (hkt : k ≤ t) (hH : 1 ≤ H)
    (hS : ∀ h n : BitVec 64, h.toNat = H * 2 ^ n.toNat → 2 ^ t ≤ h.toNat → h.toNat < 2 ^ 32 →
      S h n = R)
    (h n : BitVec 64) (hh : h.toNat = H * 2 ^ n.toNat) (h1 : 2 ^ (t - k) ≤ h.toNat)
    (h2 : h.toNat < 2 ^ 32) :
    (if BitVec.ofNat 64 (2 ^ t - 1) < h then S h n else S (h <<< k) (n + BitVec.ofNat 64 k)) = R := by
  have ht : 2 ^ t - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpt := Nat.two_pow_pos t
  have hc' : BitVec.ofNat 64 (2 ^ t - 1) < h ↔ 2 ^ t - 1 < h.toNat := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  -- `n < 32`: `2^n ≤ h < 2^32`
  have hn : n.toNat < 32 := by
    have : 2 ^ n.toNat ≤ h.toNat := by rw [hh]; exact Nat.le_mul_of_pos_left _ hH
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt this h2)
  by_cases hc : BitVec.ofNat 64 (2 ^ t - 1) < h
  · simp only [hc, ↓reduceIte]; exact hS h n hh (by have := hc'.1 hc; omega) h2
  · simp only [hc, ↓reduceIte]
    have hlt : h.toNat < 2 ^ t := by have := mt hc'.2 hc; omega
    have hkt2 : 2 ^ t * 2 ^ k = 2 ^ 32 := by rw [← Nat.pow_add, htk]
    have hlo : 2 ^ (t - k) * 2 ^ k = 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    have hsh : (h <<< k).toNat = h.toNat * 2 ^ k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      calc h.toNat * 2 ^ k < 2 ^ t * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
        _ = 2 ^ 32 := hkt2
        _ < 2 ^ 64 := by decide
    have hnk : (n + BitVec.ofNat 64 k).toNat = n.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    apply hS
    · rw [hsh, hnk, hh, Nat.pow_add, Nat.mul_assoc]
    · rw [hsh, ← hlo]; exact Nat.mul_le_mul_right _ h1
    · rw [hsh, ← hkt2]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)

section
variable (a sg : BitVec 64) (H : Nat) (hH : 1 ≤ H)
  (hlog : ∀ n : Nat, H * 2 ^ n < 2 ^ 32 → 2 ^ 31 ≤ H * 2 ^ n → n = 63 - Nat.log2 a.toNat)

include hH hlog in
theorem dS1_eq (h n : BitVec 64) (hh : h.toNat = H * 2 ^ n.toNat) (h1 : 2 ^ 30 ≤ h.toNat)
    (h2 : h.toNat < 2 ^ 32) :
    dS1 a h n sg = dTail a (BitVec.ofNat 64 (63 - Nat.log2 a.toNat)) sg := by
  unfold dS1
  by_cases hc : 0x7fffffff#64 < h
  · have : 0x7fffffff < h.toNat := hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← hlog n.toNat (by omega) (by omega)]
    exact (Nat.mod_eq_of_lt n.isLt).symm
  · have : ¬ 0x7fffffff < h.toNat := hc
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
    congr 1
    have hn : n.toNat < 32 := by
      have : 2 ^ n.toNat ≤ h.toNat := by rw [hh]; exact Nat.le_mul_of_pos_left _ hH
      exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt this h2)
    have h21 : H * 2 ^ (n.toNat + 1) = h.toNat * 2 := by rw [hh, Nat.pow_succ, Nat.mul_assoc]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      ← hlog (n.toNat + 1) (by omega) (by omega)]

include hH hlog in
theorem dS2_eq (h n : BitVec 64) (hh : h.toNat = H * 2 ^ n.toNat) (h1 : 2 ^ 28 ≤ h.toNat)
    (h2 : h.toNat < 2 ^ 32) :
    dS2 a h n sg = dTail a (BitVec.ofNat 64 (63 - Nat.log2 a.toNat)) sg :=
  d_step (S := fun h n => dS1 a h n sg) (k := 2) (t := 30) rfl (by decide) hH
    (fun h n hh h1 h2 => dS1_eq a sg H hH hlog h n hh h1 h2) h n hh h1 h2

include hH hlog in
theorem dS4_eq (h n : BitVec 64) (hh : h.toNat = H * 2 ^ n.toNat) (h1 : 2 ^ 24 ≤ h.toNat)
    (h2 : h.toNat < 2 ^ 32) :
    dS4 a h n sg = dTail a (BitVec.ofNat 64 (63 - Nat.log2 a.toNat)) sg :=
  d_step (S := fun h n => dS2 a h n sg) (k := 4) (t := 28) rfl (by decide) hH
    (fun h n hh h1 h2 => dS2_eq a sg H hH hlog h n hh h1 h2) h n hh h1 h2

end

/-- `didfAbs` on `|i|` (`a`, at most `2^63`) and the sign (`sg`) is the model's `roundExact`. -/
theorem didfAbs_val (s : Bool) (a sg : BitVec 64) (hsg : sg = if s then 0x800#64 else 0#64)
    (ha : a.toNat ≤ 2 ^ 63) (hz : a.toNat = 0 → s = false) :
    didfAbs a sg = roundExact s a.toNat 0 := by
  have hhi : (a >>> 32).toNat = a.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold didfAbs
  by_cases hsmall : a >>> 32 = 0#64
  · have hA : a.toNat < 2 ^ 32 := by
      have := congrArg BitVec.toNat hsmall; rw [hhi] at this; simp at this; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hsmall)]
    have hb : (if 0xffff#64 < a then u32S8 true a (sg ||| 0x41d#64)
        else u32S8 true (a <<< 16) (sg ||| 0x40d#64)) = u32Bits true a (sg ||| 0x41d#64) := by
      unfold u32Bits; subst hsg; cases s <;> rfl
    rw [hb]
    by_cases h0 : a.toNat = 0
    · have : a = 0#64 := BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
      rw [hz h0, h0, this]; exact u32Bits_zero _
    · exact u32Bits_val true s a _ (by subst hsg; cases s <;> rfl) h0 hA
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsmall)]
    have hA : 2 ^ 32 ≤ a.toNat := by
      have : (a >>> 32).toNat ≠ 0 := fun h => hsmall (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      rw [hhi] at this; omega
    have ha0 : a.toNat ≠ 0 := by omega
    obtain ⟨hlo, hhi'⟩ := log2_bounds ha0
    have hL1 : 32 ≤ Nat.log2 a.toNat := (Nat.le_log2 ha0).2 hA
    have hL2 : Nat.log2 a.toNat ≤ 63 := by
      have := (Nat.log2_lt ha0).2 (show a.toNat < 2 ^ 64 by omega); omega
    have hlog : ∀ n : Nat, a.toNat / 2 ^ 32 * 2 ^ n < 2 ^ 32 →
        2 ^ 31 ≤ a.toNat / 2 ^ 32 * 2 ^ n → n = 63 - Nat.log2 a.toNat := by
      intro n hn1 hn2
      have hH : 2 ^ (Nat.log2 a.toNat - 32) ≤ a.toNat / 2 ^ 32 ∧
          a.toNat / 2 ^ 32 < 2 ^ (Nat.log2 a.toNat - 32 + 1) := by
        constructor
        · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
            (by rw [← Nat.pow_add, show Nat.log2 a.toNat - 32 + 32 = Nat.log2 a.toNat by omega]; exact hlo)
        · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
            (by rw [← Nat.pow_add, show Nat.log2 a.toNat - 32 + 1 + 32 = Nat.log2 a.toNat + 1 by omega]; exact hhi')
      generalize a.toNat / 2 ^ 32 = H at hH hn1 hn2
      have e1 : 2 ^ (Nat.log2 a.toNat - 32 + n) ≤ H * 2 ^ n := by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ hH.1
      have e2 : H * 2 ^ n < 2 ^ (Nat.log2 a.toNat - 32 + 1 + n) := by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hH.2 (Nat.two_pow_pos _)
      have f1 : Nat.log2 a.toNat - 32 + n < 32 :=
        (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt e1 hn1)
      have f2 : 31 < Nat.log2 a.toNat - 32 + 1 + n :=
        (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt hn2 e2)
      omega
    have hH1 : 1 ≤ a.toNat / 2 ^ 32 := by omega
    have hH31 : a.toNat / 2 ^ 32 ≤ 2 ^ 31 := by omega
    have hfin := dTail_val s a sg hsg hA ha
    rw [← hfin]
    have hd := fun h n hh h1 h2 => dS4_eq a sg (a.toNat / 2 ^ 32) hH1 hlog h n hh h1 h2
    have sh : ∀ k, k ≤ 24 → a.toNat / 2 ^ 32 < 2 ^ (32 - k) →
        ((a >>> 32) <<< k).toNat = a.toNat / 2 ^ 32 * 2 ^ k := by
      intro k hk hlt
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hhi, Nat.mod_eq_of_lt]
      calc a.toNat / 2 ^ 32 * 2 ^ k < 2 ^ (32 - k) * 2 ^ k :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
        _ = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
        _ < 2 ^ 64 := by decide
    by_cases h48 : a < 0x1000000000000#64
    · have h48' : a.toNat < 2 ^ 48 := h48
      rw [ite_eq_left_of_eq_true _ _ (eq_true h48)]
      have hs16 := sh 16 (by omega) (by omega)
      by_cases h24 : 0xffffff#64 < (a >>> 32) <<< 16
      · have h24' : 0xffffff < ((a >>> 32) <<< 16).toNat := h24
        rw [ite_eq_left_of_eq_true _ _ (eq_true h24)]
        exact hd _ _ (by rw [hs16]; rfl) (by omega) (by omega)
      · have h24' : ¬ 0xffffff < ((a >>> 32) <<< 16).toNat := h24
        rw [ite_eq_right_of_eq_false _ _ (eq_false h24)]
        have hs24 := sh 24 (by omega) (by omega)
        exact hd _ _ (by rw [hs24]; rfl) (by omega) (by omega)
    · have h48' : ¬ a.toNat < 2 ^ 48 := h48
      rw [ite_eq_right_of_eq_false _ _ (eq_false h48)]
      by_cases h24 : 0xffffff#64 < a >>> 32
      · have h24' : 0xffffff < (a >>> 32).toNat := h24
        rw [ite_eq_left_of_eq_true _ _ (eq_true h24)]
        exact hd _ _ (by rw [hhi]; simp) (by omega) (by omega)
      · have h24' : ¬ 0xffffff < (a >>> 32).toNat := h24
        rw [ite_eq_right_of_eq_false _ _ (eq_false h24)]
        have hs8 := sh 8 (by omega) (by omega)
        exact hd _ _ (by rw [hs8]; rfl) (by omega) (by omega)

/-- The transcription is the model, on all `2^64` inputs. -/
theorem didfImpl_eq (x : BitVec 64) : didfImpl x = ofInt64 x := by
  unfold didfImpl ofInt64
  have hI := BitVec.toInt_eq_toNat_cond x
  have hx := x.isLt
  simp only [Nat.reducePow] at hI hx
  by_cases hs : x.slt 0#64 = true
  · have hneg : x.toInt < 0 := by
      have := BitVec.slt_iff_toInt_lt.1 hs; simpa using this
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs), decide_eq_true hneg]
    have hge : 9223372036854775808 ≤ x.toNat := by rw [hI] at hneg; split at hneg <;> omega
    have hn : (-x).toNat = x.toInt.natAbs := by
      rw [BitVec.toNat_neg, hI]; split <;> omega
    exact (didfAbs_val true (-x) _ rfl (by rw [hn, hI]; split <;> omega)
      (fun h => absurd h (by rw [hn]; omega))).trans (by rw [hn])
  · have hnn : ¬ x.toInt < 0 := by
      intro h; exact hs (BitVec.slt_iff_toInt_lt.2 (by simpa using h))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs), decide_eq_false hnn]
    have hn : x.toNat = x.toInt.natAbs := by rw [hI]; split <;> omega
    exact (didfAbs_val false x _ rfl (by rw [hn, hI]; split <;> omega) (fun _ => rfl)).trans
      (by rw [hn])

end Builtins.Float

