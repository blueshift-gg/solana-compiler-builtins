import Builtins.Float.Round
import Ieee754.Binary64.IntConv

/-!
# `u32_bits`: the exact conversion of a 32-bit magnitude

`src/float/floatunsidf.rs`'s `u32_bits`, shared by `__floatunsidf`, `__floatsidf` and the
small path of `__floatdidf`: a binary search normalizes `a < 2^32` to bit 31 (five steps,
`u32Bits` … `u32S1`, each "below `2^t`: shift by `k` and lower the exponent by `k`"), then
`u32Tail` packs `(a << 21) + (e << 52)`. `z` says whether the last step keeps the zero
test (a build that knows `a ≠ 0` drops it).

* The `_hi`/`_lo` lemmas take one stage in the forms the symbolic run of the bytecode
  leaves (layer 1 of the three builtins).
* `u32Bits_eq`: every stage ends in `u32Fin`, `a` shifted to bit 31 (`u32_step`,
  `u32Fin_shift`); `u32Fin_toNat` reads it as a number; `roundExact_exact` is the model's
  value of an exact conversion; `u32Bits_val` puts them together: from the exponent base
  `0x41d` (`0xc1d`) the result is `roundExact false a 0` (`roundExact true a 0`).
-/

namespace Builtins.Float

open Ieee754.Binary64

/-- The end of `u32_bits` (`src/float/floatunsidf.rs`): `(x << 21) + (e << 52)`. -/
def u32Tail (a e : BitVec 64) : BitVec 64 := (a <<< 21) + (e <<< 52)

/-- The last step (shift by 1); `z`: with the zero test on its shift side (a build
that knows `a ≠ 0` leaves it out). -/
def u32S1 (z : Bool) (a e : BitVec 64) : BitVec 64 :=
  if 0x7fffffff#64 < a then u32Tail a e
  else if z = true ∧ a = 0 then 0 else u32Tail (a <<< 1) (e - 1)

def u32S2 (z : Bool) (a e : BitVec 64) : BitVec 64 :=
  if 0x3fffffff#64 < a then u32S1 z a e else u32S1 z (a <<< 2) (e - 2)

def u32S4 (z : Bool) (a e : BitVec 64) : BitVec 64 :=
  if 0xfffffff#64 < a then u32S2 z a e else u32S2 z (a <<< 4) (e - 4)

def u32S8 (z : Bool) (a e : BitVec 64) : BitVec 64 :=
  if 0xffffff#64 < a then u32S4 z a e else u32S4 z (a <<< 8) (e - 8)

/-- `u32_bits a e`, step by step: the binary search normalizing `a < 2^32` to bit 31,
then `u32Tail`. -/
def u32Bits (z : Bool) (a e : BitVec 64) : BitVec 64 :=
  if 0xffff#64 < a then u32S8 z a e else u32S8 z (a <<< 16) (e - 16)

/-! ## One stage at a time, in the forms the symbolic run leaves -/

theorem u32Bits_hi {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : 0xffff#64 < a) :
    u32Bits z a e = u32S8 z a e := by rw [u32Bits, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem u32Bits_lo {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : a ≤ 0xffff#64) :
    u32Bits z a e = u32S8 z (a <<< 16) (e + 0xfffffffffffffff0#64) := by
  rw [u32Bits, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    show e - 16 = e + 0xfffffffffffffff0#64 by rw [BitVec.sub_eq_add_neg]; rfl]
theorem u32S8_hi {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : 0xffffff#64 < a) :
    u32S8 z a e = u32S4 z a e := by rw [u32S8, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem u32S8_lo {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : a ≤ 0xffffff#64) :
    u32S8 z a e = u32S4 z (a <<< 8) (e + 0xfffffffffffffff8#64) := by
  rw [u32S8, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    show e - 8 = e + 0xfffffffffffffff8#64 by rw [BitVec.sub_eq_add_neg]; rfl]
theorem u32S4_hi {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : 0xfffffff#64 < a) :
    u32S4 z a e = u32S2 z a e := by rw [u32S4, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem u32S4_lo {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : a ≤ 0xfffffff#64) :
    u32S4 z a e = u32S2 z (a <<< 4) (e + 0xfffffffffffffffc#64) := by
  rw [u32S4, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    show e - 4 = e + 0xfffffffffffffffc#64 by rw [BitVec.sub_eq_add_neg]; rfl]
theorem u32S2_hi {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : 0x3fffffff#64 < a) :
    u32S2 z a e = u32S1 z a e := by rw [u32S2, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem u32S2_lo {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : a ≤ 0x3fffffff#64) :
    u32S2 z a e = u32S1 z (a <<< 2) (e + 0xfffffffffffffffe#64) := by
  rw [u32S2, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    show e - 2 = e + 0xfffffffffffffffe#64 by rw [BitVec.sub_eq_add_neg]; rfl]
theorem u32S1_hi {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : 0x7fffffff#64 < a) :
    u32S1 z a e = a <<< 21 + e <<< 52 := by
  rw [u32S1, ite_eq_left_of_eq_true _ _ (eq_true h), u32Tail]
theorem u32S1_zero {a : BitVec 64} (e : BitVec 64) (h : a = 0#64) :
    u32S1 true a e = 0#64 := by
  subst h; rfl

theorem shl_sub_one_52 (e : BitVec 64) :
    (e - 1#64) <<< 52 = e <<< 52 + 18442240474082181120#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_sub,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have := e.isLt
  generalize e.toNat = n at *
  show ((2 ^ 64 - 1 + n) % 2 ^ 64) * 2 ^ 52 % 2 ^ 64 =
    (n * 2 ^ 52 % 2 ^ 64 + 18442240474082181120) % 2 ^ 64
  omega

theorem u32S1_lo {z : Bool} {a : BitVec 64} (e : BitVec 64) (h : a ≤ 0x7fffffff#64)
    (h0 : ¬ a = 0#64) :
    u32S1 z a e = a <<< 22 + (e <<< 52 + 18442240474082181120#64) := by
  rw [u32S1, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h0 h'.2)), u32Tail,
    ← BitVec.shiftLeft_add, show (1 : BitVec 64) = 1#64 from rfl, shl_sub_one_52]

/-- Without the zero test (`u32S1 false`), the same. -/
theorem u32S1_lo' {a : BitVec 64} (e : BitVec 64) (h : a ≤ 0x7fffffff#64) :
    u32S1 false a e = a <<< 22 + (e <<< 52 + 18442240474082181120#64) := by
  rw [u32S1, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h' => Bool.false_ne_true h'.1)), u32Tail,
    ← BitVec.shiftLeft_add, show (1 : BitVec 64) = 1#64 from rfl, shl_sub_one_52]

/-! ## The binary search normalizes -/

/-- What every stage computes: `a` shifted to bit 31 and `e` lowered by the shift. -/
def u32Fin (a e : BitVec 64) : BitVec 64 :=
  u32Tail (a <<< (31 - Nat.log2 a.toNat)) (e - BitVec.ofNat 64 (31 - Nat.log2 a.toNat))

/-- Shifting first by `k` (and lowering `e` by `k`) ends in the same place. -/
theorem u32Fin_shift (a e : BitVec 64) (k : Nat) (ha : a.toNat ≠ 0)
    (hk : Nat.log2 a.toNat + k ≤ 31) :
    u32Fin (a <<< k) (e - BitVec.ofNat 64 k) = u32Fin a e := by
  obtain ⟨-, h2⟩ := log2_bounds ha
  have hlt : a.toNat * 2 ^ k < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos k))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hsh : (a <<< k).toNat = a.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  unfold u32Fin
  rw [hsh, log2_mul_pow ha]
  have hj : 31 - (Nat.log2 a.toNat + k) + k = 31 - Nat.log2 a.toNat := by omega
  congr 1
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsh]
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k, hj]
  · rw [BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_comm, hj]

/-- One step: below `2^t` (`t + k = 32`), shift by `k`; the next stage normalizes
inputs from `2^t`. -/
theorem u32_step {S : BitVec 64 → BitVec 64 → BitVec 64} {k t : Nat} (htk : t + k = 32) (hkt' : k ≤ t)
    (hS : ∀ a e, 2 ^ t ≤ a.toNat → a.toNat < 2 ^ 32 → S a e = u32Fin a e)
    (a e : BitVec 64) (h1 : 2 ^ (t - k) ≤ a.toNat) (h2 : a.toNat < 2 ^ 32) :
    (if BitVec.ofNat 64 (2 ^ t - 1) < a then S a e else S (a <<< k) (e - BitVec.ofNat 64 k)) =
      u32Fin a e := by
  have ht : 2 ^ t - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpt := Nat.two_pow_pos t
  have hc' : BitVec.ofNat 64 (2 ^ t - 1) < a ↔ 2 ^ t - 1 < a.toNat := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  by_cases hc : BitVec.ofNat 64 (2 ^ t - 1) < a
  · simp only [hc, ↓reduceIte]; exact hS a e (by have := hc'.1 hc; omega) h2
  · simp only [hc, ↓reduceIte]
    have := mt hc'.2 hc
    have ha : a.toNat ≠ 0 := by have := Nat.two_pow_pos (t - k); omega
    have hlt : a.toNat < 2 ^ t := by omega
    have hlog : Nat.log2 a.toNat < t := (Nat.log2_lt ha).2 hlt
    have hkt : 2 ^ t * 2 ^ k = 2 ^ 32 := by rw [← Nat.pow_add, htk]
    have hlo : 2 ^ (t - k) * 2 ^ k = 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    have hsh : (a <<< k).toNat = a.toNat * 2 ^ k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      calc a.toNat * 2 ^ k < 2 ^ t * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
        _ = 2 ^ 32 := hkt
        _ < 2 ^ 64 := by decide
    rw [hS _ _ (by rw [hsh, ← hlo]; exact Nat.mul_le_mul_right _ h1)
      (by rw [hsh, ← hkt]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k))]
    exact u32Fin_shift a e k ha (by omega)

theorem u32S1_eq (z : Bool) (a e : BitVec 64) (h1 : 2 ^ 30 ≤ a.toNat) (h2 : a.toNat < 2 ^ 32) :
    u32S1 z a e = u32Fin a e := by
  have ha : a.toNat ≠ 0 := by omega
  have ha' : a ≠ 0 := fun h => ha (by simp [h])
  unfold u32S1 u32Fin
  by_cases hc : 0x7fffffff#64 < a
  · have : 0x7fffffff < a.toNat := hc
    simp only [hc, ↓reduceIte]; rw [log2_eq_of_bounds (L := 31) (by omega) h2]; simp
  · have : ¬ 0x7fffffff < a.toNat := hc
    simp only [hc, ha', and_false, ↓reduceIte]; rw [log2_eq_of_bounds (L := 30) h1 (by omega)]; rfl

theorem u32S2_eq (z : Bool) (a e : BitVec 64) (h1 : 2 ^ 28 ≤ a.toNat) (h2 : a.toNat < 2 ^ 32) :
    u32S2 z a e = u32Fin a e :=
  u32_step (k := 2) (t := 30) rfl (by decide) (u32S1_eq z) a e h1 h2

theorem u32S4_eq (z : Bool) (a e : BitVec 64) (h1 : 2 ^ 24 ≤ a.toNat) (h2 : a.toNat < 2 ^ 32) :
    u32S4 z a e = u32Fin a e :=
  u32_step (k := 4) (t := 28) rfl (by decide) (u32S2_eq z) a e h1 h2

theorem u32S8_eq (z : Bool) (a e : BitVec 64) (h1 : 2 ^ 16 ≤ a.toNat) (h2 : a.toNat < 2 ^ 32) :
    u32S8 z a e = u32Fin a e :=
  u32_step (k := 8) (t := 24) rfl (by decide) (u32S4_eq z) a e h1 h2

theorem u32Bits_eq (z : Bool) (a e : BitVec 64) (h1 : 1 ≤ a.toNat) (h2 : a.toNat < 2 ^ 32) :
    u32Bits z a e = u32Fin a e :=
  u32_step (k := 16) (t := 16) rfl (by decide) (u32S8_eq z) a e h1 h2

theorem u32Bits_zero (e : BitVec 64) : u32Bits true 0 e = 0 := by
  simp [u32Bits, u32S8, u32S4, u32S2, u32S1]

end Builtins.Float

namespace Builtins.Float

open Ieee754.Binary64

/-- `u32Fin` as a number: `(e - (31 - L))·2^52 + a·2^(52 - L)` (mod `2^64`), `L = log2 a`,
for `0 < a < 2^32` and `e ≥ 31`. -/
theorem u32Fin_toNat (a e : BitVec 64) (h1 : a.toNat ≠ 0) (h2 : a.toNat < 2 ^ 32)
    (he : 31 ≤ e.toNat) :
    (u32Fin a e).toNat = ((e.toNat - (31 - Nat.log2 a.toNat)) * 2 ^ 52 +
      a.toNat * 2 ^ (52 - Nat.log2 a.toNat)) % 2 ^ 64 := by
  obtain ⟨-, hb⟩ := log2_bounds h1
  have hL : Nat.log2 a.toNat < 32 := (Nat.log2_lt h1).2 h2
  generalize hLd : Nat.log2 a.toNat = L at hb hL ⊢
  have hj : a.toNat * 2 ^ (31 - L) < 2 ^ 32 := by
    calc a.toNat * 2 ^ (31 - L) < 2 ^ (L + 1) * 2 ^ (31 - L) :=
          Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
      _ = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
  have hsh : (a <<< (31 - L)).toNat = a.toNat * 2 ^ (31 - L) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have h21 : (a <<< (31 - L) <<< 21).toNat = a.toNat * 2 ^ (52 - L) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsh, Nat.mul_assoc, ← Nat.pow_add,
      show 31 - L + 21 = 52 - L by omega]
    apply Nat.mod_eq_of_lt
    calc a.toNat * 2 ^ (52 - L) = a.toNat * 2 ^ (31 - L) * 2 ^ 21 := by
          rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      _ < 2 ^ 32 * 2 ^ 21 := Nat.mul_lt_mul_of_pos_right hj (by decide)
      _ < 2 ^ 64 := by decide
  have hsub : (e - BitVec.ofNat 64 (31 - L)).toNat = e.toNat - (31 - L) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 31 - L < 2 ^ 64)]
    have := e.isLt
    omega
  unfold u32Fin u32Tail
  rw [hLd, BitVec.toNat_add, h21, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hsub]
  generalize (e.toNat - (31 - L)) * 2 ^ 52 = p
  generalize a.toNat * 2 ^ (52 - L) = q
  omega

/-- An exact conversion: a nonzero `A < 2^53` is a normal binary64 with biased exponent
`log2 A + 1023` and significand `A · 2^(52 - log2 A)` (implicit bit included). -/
theorem roundExact_exact (s : Bool) (A : Nat) (h0 : A ≠ 0) (h : A < 2 ^ 53) :
    roundExact s A 0 = BitVec.ofNat 64 (signBit s + ((Nat.log2 A + 1022) * 2 ^ 52 +
      A * 2 ^ (52 - Nat.log2 A))) := by
  obtain ⟨hlo, hhi⟩ := log2_bounds h0
  have hL : Nat.log2 A < 53 := (Nat.log2_lt h0).2 h
  generalize Nat.log2 A = L at hlo hhi hL
  have hN1 : 2 ^ 52 ≤ A * 2 ^ (52 - L) := by
    calc 2 ^ 52 = 2 ^ L * 2 ^ (52 - L) := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ A * 2 ^ (52 - L) := Nat.mul_le_mul_right _ hlo
  have hN2 : A * 2 ^ (52 - L) < 2 ^ (52 + 1) := by
    calc A * 2 ^ (52 - L) < 2 ^ (L + 1) * 2 ^ (52 - L) :=
          Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)
      _ = 2 ^ (52 + 1) := by rw [← Nat.pow_add]; congr 1; omega
  rw [← roundExact_mul_pow s A 0 (52 - L),
    roundExact_normal s (P := 52) _ (by omega) hN1 hN2 (by omega), Nat.sub_self,
    shiftRightRNE_zero,
    show ((0 : Int) - ((52 - L : Nat) : Int) + ((52 : Nat) : Int) + 1022).toNat = L + 1022 by
      omega]
  generalize A * 2 ^ (52 - L) = N at hN1 hN2
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp only [Nat.reducePow] at hN2 ⊢; omega))]

/-- `u32Bits` from the exponent base `0x41d` (`s = false`) or `0xc1d` (`s = true`, the sign
bit folded in) is the model's exact conversion of `±a`, for `0 < a < 2^32`. -/
theorem u32Bits_val (z s : Bool) (a e : BitVec 64) (he : e = if s then 0xc1d#64 else 0x41d#64)
    (h0 : a.toNat ≠ 0) (h : a.toNat < 2 ^ 32) :
    u32Bits z a e = roundExact s a.toNat 0 := by
  have het : e.toNat = if s then 3101 else 1053 := by subst he; cases s <;> rfl
  rw [u32Bits_eq z _ _ (by omega) h]
  apply BitVec.eq_of_toNat_eq
  rw [u32Fin_toNat _ _ h0 h (by rw [het]; split <;> omega),
    roundExact_exact s _ h0 (by omega), BitVec.toNat_ofNat]
  have hL : Nat.log2 a.toNat < 32 := (Nat.log2_lt h0).2 h
  have hq : a.toNat * 2 ^ (52 - Nat.log2 a.toNat) < 2 ^ 53 := by
    obtain ⟨-, hb⟩ := log2_bounds h0
    calc _ < 2 ^ (Nat.log2 a.toNat + 1) * 2 ^ (52 - Nat.log2 a.toNat) :=
          Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
      _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
  generalize Nat.log2 a.toNat = L at hL hq
  generalize a.toNat * 2 ^ (52 - L) = q at hq
  rw [het]
  cases s
  · simp only [signBit, Bool.false_eq_true, ite_false, Nat.zero_add]
    rw [show (1053 - (31 - L)) * 2 ^ 52 = (L + 1022) * 2 ^ 52 by congr 1; omega]
  · simp only [signBit, ite_true]
    rw [show (3101 - (31 - L)) * 2 ^ 52 = 2 ^ 63 + (L + 1022) * 2 ^ 52 by
      rw [show 3101 - (31 - L) = 2048 + (L + 1022) by omega, Nat.add_mul]]
    omega

/-- `(x << 32) >> 32` is the low half, zero-extended. -/
theorem zext32_toNat (x : BitVec 64) : ((x <<< 32) >>> 32).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by decide)]

end Builtins.Float
