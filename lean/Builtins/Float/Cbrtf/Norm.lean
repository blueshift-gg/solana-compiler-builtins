import Builtins.Float.Cbrtf.Impl

/-!
# `cbrtf`: the operand's scaled significand is in `[2^39, 2^42)`

The facts the layer-1 proof needs at the join `e + 42`, where the invariant states
`2^39 ≤ w < 2^42` (so that the tail never divides by zero):

* `cbrtf_E`: the bytecode's `E = (x >> 23) & 0xff` and its range on a normal operand;
* `cbrtf_q_shift`: for `1 ≤ E ≤ 254`, the multiplication `(E·0x5556 + 0x7aaba) >> 16` is
  `(E + 23) / 3` and the shift `E - 3q + 39` is `16 + (E + 23) mod 3` (checked on every
  `E` by `decide +kernel`);
* `cbrtf_normal_range`: so `w = (m | 2^23) << shift` is in `[2^39, 2^42)`;
* `cbrtf_mask`: `x & 0x7fffff` as `x mod 2^23`, for the subnormal paths (`omega`).
-/

namespace Builtins.Float

theorem cbrtf_mask (a : Nat) : a &&& 8388607 = a % 8388608 :=
  Nat.and_two_pow_sub_one_eq_mod a 23

/-- The bytecode's `E` (as `simp` reads it) and its range on a normal operand. -/
theorem cbrtf_E (x : BitVec 64)
    (h : BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) + 18446744073709551615#64 < 254#64) :
    1 ≤ x.toNat >>> 23 % 256 ∧ x.toNat >>> 23 % 256 ≤ 254 := by
  have e : (BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23))).toNat = x.toNat >>> 23 % 256 := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]; omega
  rw [BitVec.lt_def, BitVec.toNat_add, e] at h
  simp only [BitVec.toNat_ofNat] at h
  have : x.toNat >>> 23 % 256 < 256 := Nat.mod_lt _ (by decide)
  omega

/-- The table behind `cbrtf_q_shift`: every `E < 256` checked. -/
theorem cbrtf_q_shift_all : (List.range 256).all (fun E => !(1 ≤ E && E ≤ 254) ||
    (E * 21846 + 502458) / 65536 == (E + 23) / 3 &&
    ((((E % 18446744073709551616 +
      ((E % 18446744073709551616 * 21846 + 502458) % 18446744073709551616) >>> 16 *
        18446744073709551613 % 18446744073709551616 + 39) % 18446744073709551616) <<< 32 %
      18446744073709551616) >>> 32 % 64) == 16 + (E + 23) % 3) = true := by
  decide +kernel

/-- On every `1 ≤ E ≤ 254`: `q = (E + 23) / 3` and the shift is `16 + (E + 23) mod 3`. -/
theorem cbrtf_q_shift (E : Nat) (h0 : E < 256) (h1 : 1 ≤ E) (h2 : E ≤ 254) :
    (E * 21846 + 502458) / 65536 = (E + 23) / 3 ∧
    ((((E % 18446744073709551616 +
      ((E % 18446744073709551616 * 21846 + 502458) % 18446744073709551616) >>> 16 *
        18446744073709551613 % 18446744073709551616 + 39) % 18446744073709551616) <<< 32 %
      18446744073709551616) >>> 32 % 64) = 16 + (E + 23) % 3 := by
  have := List.all_eq_true.1 cbrtf_q_shift_all E (List.mem_range.2 h0)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.and_eq_false_imp] at this
  rcases this with h | h
  · simp_all
  · exact h

/-- The normal operand's `w` is in `[2^39, 2^42)`. -/
theorem cbrtf_normal_range (x : BitVec 64)
    (h : BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) + 18446744073709551615#64 < 254#64) :
    549755813888 ≤ (x.toNat &&& 8388607 ||| 8388608) <<< cbrtfShift x % 18446744073709551616 ∧
      (x.toNat &&& 8388607 ||| 8388608) <<< cbrtfShift x % 18446744073709551616 < 4398046511104 := by
  obtain ⟨h1, h2⟩ := cbrtf_E x h
  have hs := (cbrtf_q_shift _ (Nat.mod_lt _ (by decide)) h1 h2).2
  have hs' : cbrtfShift x = 16 + (x.toNat >>> 23 % 256 + 23) % 3 := by unfold cbrtfShift; exact hs
  rw [hs', cbrtf_mask, show (8388608 : Nat) = 2 ^ 23 from rfl,
    Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
  have hm : x.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  generalize x.toNat % 2 ^ 23 = m at hm ⊢
  have : (x.toNat >>> 23 % 256 + 23) % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize (x.toNat >>> 23 % 256 + 23) % 3 = r at this ⊢
  clear hs hs' h h1 h2
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with e | e | e <;> subst e <;>
    simp only [Nat.reducePow, Nat.reduceAdd] <;> omega

/-- `cbrtf_normal_range` with the shift written out, as the layer-1 goals state it. -/
theorem cbrtf_normal_range' (x : BitVec 64)
    (h : BitVec.setWidth 64 (BitVec.setWidth 8 (x >>> 23)) + 18446744073709551615#64 < 254#64) :
    549755813888 ≤ (x.toNat &&& 8388607 ||| 8388608) <<<
        ((((x.toNat >>> 23 % 256 % 18446744073709551616 +
      ((x.toNat >>> 23 % 256 % 18446744073709551616 * 21846 + 502458) % 18446744073709551616) >>> 16 *
        18446744073709551613 % 18446744073709551616 + 39) % 18446744073709551616) <<< 32 %
      18446744073709551616) >>> 32 % 64) %
        18446744073709551616 ∧
      (x.toNat &&& 8388607 ||| 8388608) <<<
        ((((x.toNat >>> 23 % 256 % 18446744073709551616 +
      ((x.toNat >>> 23 % 256 % 18446744073709551616 * 21846 + 502458) % 18446744073709551616) >>> 16 *
        18446744073709551613 % 18446744073709551616 + 39) % 18446744073709551616) <<< 32 %
      18446744073709551616) >>> 32 % 64) %
        18446744073709551616 < 4398046511104 :=
  cbrtf_normal_range x h

end Builtins.Float
