import Builtins.Float.Cbrt.Impl

/-!
# `cbrt`: the normal operand's scaled significand is in `[2^52, 2^55)`

The facts the layer-1 proof needs at the join `e + 32`, where the invariant states
`2^52 ≤ w < 2^55` (so that no divisor of the tail is zero), and that layer 2 reads:

* `cbrt64_E`: the bytecode's `E = (x >> 52) & 0x7ff` and its range on a normal operand;
* `cbrt64_q_shift`: for `1 ≤ E ≤ 2046`, the multiplication `((E + 2043)·0x5556) >> 16` is
  `(E + 2043) / 3` and the shift (`cbrtShift`) is `E mod 3` (checked on every `E` by
  `decide +kernel`);
* `cbrt64_normal_range`: so `w = (m | 2^52) << (E mod 3)` is in `[2^52, 2^55)`;
* `cbrt64_mask52`: `x & (2^52 - 1)` as `x mod 2^52`.
-/

namespace Builtins.Float

theorem cbrt64_mask52 (a : Nat) : a &&& 4503599627370495 = a % 4503599627370496 :=
  Nat.and_two_pow_sub_one_eq_mod a 52

theorem cbrt64_E_toNat (x : BitVec 64) : (x >>> 52 &&& 2047#64).toNat = x.toNat >>> 52 &&& 2047 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]; rfl

theorem cbrt64_E_lt (x : BitVec 64) : x.toNat >>> 52 &&& 2047 < 2048 :=
  Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)

/-- The bytecode's `E` and its range on a normal operand. -/
theorem cbrt64_E (x : BitVec 64)
    (h : (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64) :
    1 ≤ x.toNat >>> 52 &&& 2047 ∧ x.toNat >>> 52 &&& 2047 ≤ 2046 := by
  rw [BitVec.lt_def, BitVec.toNat_add, cbrt64_E_toNat] at h
  simp only [BitVec.toNat_ofNat] at h
  have := cbrt64_E_lt x
  omega

/-- The table behind `cbrt64_q_shift`: every `E < 2048` checked. -/
theorem cbrt64_q_shift_all : (List.range 2048).all (fun E => !(1 ≤ E && E ≤ 2046) ||
    ((E + 2043) * 21846 % 18446744073709551616) >>> 16 == (E + 2043) / 3 &&
    ((((E + 2043) * 21846 % 18446744073709551616) >>> 16 * 18446744073709551613 %
      18446744073709551616 + (E + 2043) % 18446744073709551616) % 64) == E % 3) = true := by
  decide +kernel

/-- On every `1 ≤ E ≤ 2046`: `q = (E + 2043) / 3` and the shift is `E mod 3`. -/
theorem cbrt64_q_shift (E : Nat) (h0 : E < 2048) (h1 : 1 ≤ E) (h2 : E ≤ 2046) :
    ((E + 2043) * 21846 % 18446744073709551616) >>> 16 = (E + 2043) / 3 ∧
    (((E + 2043) * 21846 % 18446744073709551616) >>> 16 * 18446744073709551613 %
      18446744073709551616 + (E + 2043) % 18446744073709551616) % 64 = E % 3 := by
  have := List.all_eq_true.1 cbrt64_q_shift_all E (List.mem_range.2 h0)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.and_eq_false_imp] at this
  rcases this with h | h
  · simp_all
  · exact h

theorem cbrt64_shift_eq (x : BitVec 64)
    (h : (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64) :
    cbrtShift x = (x.toNat >>> 52 &&& 2047) % 3 := by
  obtain ⟨h1, h2⟩ := cbrt64_E x h
  exact (cbrt64_q_shift _ (cbrt64_E_lt x) h1 h2).2

theorem cbrt64_q_eq (x : BitVec 64)
    (h : (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64) :
    (cbrtQ x).toNat = ((x.toNat >>> 52 &&& 2047) + 2043) / 3 := by
  obtain ⟨h1, h2⟩ := cbrt64_E x h
  have hE := cbrt64_E_lt x
  unfold cbrtQ
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_add, cbrt64_E_toNat]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (show (x.toNat >>> 52 &&& 2047) + 2043 < 18446744073709551616 by omega)]
  exact (cbrt64_q_shift _ hE h1 h2).1

/-- The normal operand's `w` as a number: `(2^52 + f)·2^(E mod 3)`. -/
theorem cbrt64_W_eq (x : BitVec 64)
    (h : (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64) :
    (cbrtW x).toNat = (2 ^ 52 + x.toNat % 2 ^ 52) * 2 ^ ((x.toNat >>> 52 &&& 2047) % 3) := by
  unfold cbrtW
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_and, cbrt64_shift_eq x h]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [cbrt64_mask52, show (4503599627370496 : Nat) = 2 ^ 52 from rfl,
    Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq,
    Nat.add_comm (x.toNat % 2 ^ 52)]
  apply Nat.mod_eq_of_lt
  have hm : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have : 2 ^ ((x.toNat >>> 52 &&& 2047) % 3) ≤ 2 ^ 2 :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul_left (2 ^ 52 + x.toNat % 2 ^ 52) this
  simp only [Nat.reducePow] at *; omega

/-- The normal operand's `w` is in `[2^52, 2^55)`. -/
theorem cbrt64_normal_range (x : BitVec 64)
    (h : (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64) :
    4503599627370496 ≤ (cbrtW x).toNat ∧ (cbrtW x).toNat < 36028797018963968 := by
  rw [cbrt64_W_eq x h]
  have hm : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  generalize x.toNat % 2 ^ 52 = m at hm ⊢
  have : (x.toNat >>> 52 &&& 2047) % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize (x.toNat >>> 52 &&& 2047) % 3 = r at this ⊢
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with e | e | e <;> subst e <;>
    simp only [Nat.reducePow] at * <;> omega

/-- `cbrt64_normal_range` with the shift written out, as the layer-1 goals state it. -/
theorem cbrt64_normal_range' (x : BitVec 64)
    (h : (x >>> 52 &&& 2047#64) + 18446744073709551615#64 < 2046#64) :
    4503599627370496 ≤ (x.toNat &&& 4503599627370495 ||| 4503599627370496) <<<
      (((((x.toNat >>> 52 &&& 2047) + 2043) * 21846 % 18446744073709551616) >>> 16 * 18446744073709551613 %
            18446744073709551616 +
          ((x.toNat >>> 52 &&& 2047) + 2043) % 18446744073709551616) %
        64) %
    18446744073709551616 ∧
    (x.toNat &&& 4503599627370495 ||| 4503599627370496) <<<
      (((((x.toNat >>> 52 &&& 2047) + 2043) * 21846 % 18446744073709551616) >>> 16 * 18446744073709551613 %
            18446744073709551616 +
          ((x.toNat >>> 52 &&& 2047) + 2043) % 18446744073709551616) %
        64) %
    18446744073709551616 < 36028797018963968 := by
  have := cbrt64_normal_range x h
  unfold cbrtW cbrtShift at this
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_or, BitVec.toNat_and] at this
  exact this

end Builtins.Float
