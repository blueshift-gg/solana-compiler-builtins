import Builtins.Float.Adddf3.Norm
import Builtins.Float.Divdf3.Special

/-!
# `__adddf3`, layer 2: two finite nonzero operands (proved)

`addFinite_eq`: for finite nonzero `a`, `b`, the transcription's `addFinite a b` is the
model's `add a b`.

* `add_finite_eq`: the model's exact sum `z = ±P ± Q` (at the exponent `min ea eb`)
  scaled by `2^j` is `V = A₀ ± B₀` for any `A₀ = P·2^j ≥ B₀ = Q·2^j`; its sign is the
  first operand's (it has the larger magnitude) unless `z = 0`, which is `+0`; and
  `roundExact` does not see the scaling (`roundExact_mul_pow`).
* `addOrdered_eq_add`: with `|y| ≤ |x|`, `norm_spec`/`norm_order`/`norm_granular` give
  the hypotheses of `addNormalized_eq`; `A₀ = 8·Mx·2^k`, `B₀ = 8·My` and
  `j = min ex ey - (Xy - 1078)`, so both sides are the same `roundExact`.
* `addFinite_eq`: the swap, by the commutativity of the model's finite sum.
-/

namespace Builtins.Float.Adddf3

open Ieee754.Binary64

/-- `x & SIGN_BIT` is the model's sign bit. -/
theorem and_signBit (x : BitVec 64) :
    x &&& signBit = BitVec.ofNat 64 (Ieee754.Binary64.signBit (Ieee754.Binary64.sign x)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show signBit.toNat = 2 ^ 63 from rfl, Divdf3.and_two_pow_eq,
    Divdf3.testBit63, BitVec.toNat_ofNat]
  cases Ieee754.Binary64.sign x <;> decide

/-- `(x ^ y) & SIGN_BIT != 0`: the signs differ. -/
theorem sub_flag (x y : BitVec 64) :
    ((x ^^^ y) &&& signBit != 0) = (Ieee754.Binary64.sign x != Ieee754.Binary64.sign y) := by
  have h := Divdf3.sign_eq y x
  unfold Divdf3.sign at h
  rw [h]
  cases Ieee754.Binary64.sign x <;> cases Ieee754.Binary64.sign y <;> decide

theorem zeroBits_false : zeroBits false = 0 := rfl

/-- The model's rounding of a signed integer `z = (-1)^s·N`, scaled by `2^j`. -/
theorem round_signed (s : Bool) (N j : Nat) (e : Int) :
    (if signed s N = 0 then zeroBits false
      else roundExact (decide (signed s N < 0)) (signed s N).natAbs e) =
      if N * 2 ^ j = 0 then 0 else roundExact s (N * 2 ^ j) (e - j) := by
  have hp := Nat.two_pow_pos j
  by_cases hN : N = 0
  · subst hN; cases s <;> simp [signed, zeroBits_false]
  · have h1 : ¬ signed s N = 0 := by cases s <;> simp [signed] <;> omega
    have h2 : ¬ N * 2 ^ j = 0 := Nat.mul_ne_zero hN (by omega)
    rw [ite_eq_right h1, ite_eq_right h2, roundExact_mul_pow]
    cases s
    · simp only [signed, Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
      rw [decide_eq_false (by omega)]
    · simp only [signed, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
      rw [decide_eq_true (by omega)]

/-- **The model's finite sum**, scaled (see the module doc). -/
theorem add_finite_eq {a b : BitVec 64} {sa sb : Bool} {ma mb : Nat} {ea eb : Int}
    (hda : decode a = .finite sa ma ea) (hdb : decode b = .finite sb mb eb) (j A0 B0 : Nat)
    (hA : ma * 2 ^ (ea - min ea eb).toNat * 2 ^ j = A0)
    (hB : mb * 2 ^ (eb - min ea eb).toNat * 2 ^ j = B0) (hle : B0 ≤ A0) :
    add a b = if (if (sa != sb) = true then A0 - B0 else A0 + B0) = 0 then 0
      else roundExact sa (if (sa != sb) = true then A0 - B0 else A0 + B0) (min ea eb - j) := by
  unfold add
  rw [hda, hdb]
  simp only
  generalize ma * 2 ^ (ea - min ea eb).toNat = P at hA
  generalize mb * 2 ^ (eb - min ea eb).toNat = Q at hB
  generalize min ea eb = e
  subst hA hB
  have hQP : Q ≤ P := Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos j)
  have hsub : P * 2 ^ j - Q * 2 ^ j = (P - Q) * 2 ^ j := (Nat.sub_mul _ _ _).symm
  have hadd : P * 2 ^ j + Q * 2 ^ j = (P + Q) * 2 ^ j := (Nat.add_mul _ _ _).symm
  cases sa <;> cases sb <;> simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, hsub, hadd]
  · rw [← round_signed false (P + Q) j e]; congr 2 <;> simp [signed]
  · rw [← round_signed false (P - Q) j e]; congr 2 <;> simp [signed] <;> omega
  · rw [← round_signed true (P - Q) j e]; congr 2 <;> simp [signed] <;> omega
  · rw [← round_signed true (P + Q) j e]; congr 2 <;> simp [signed] <;> omega

theorem pow_shuffle (m u k : Nat) : 8 * (m * 2 ^ u) * 2 ^ k = m * 2 ^ (u + 3 + k) := by
  rw [Nat.pow_add, Nat.pow_add, show 2 ^ 3 = 8 from rfl]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem pow_shuffle' (m a b : Nat) : m * 2 ^ a * 2 ^ b = m * 2 ^ (a + b) := by
  rw [Nat.mul_assoc, ← Nat.pow_add]

/-- **Ordered operands.** With `|y| ≤ |x|`, `addOrdered x y` is the model's sum. -/
theorem addOrdered_eq_add {x y : BitVec 64} {mx my : Nat} {ex ey : Int}
    (hdx : decode x = .finite (Ieee754.Binary64.sign x) mx ex)
    (hdy : decode y = .finite (Ieee754.Binary64.sign y) my ey)
    (hxy : y.toNat % 2 ^ 63 ≤ x.toNat % 2 ^ 63) :
    addOrdered x y = add x y := by
  obtain ⟨u, hu, hMx, hMx1, hMx2, hXx, hXx1, hXx2, hex, hcx⟩ := norm_spec hdx
  obtain ⟨v, hv, hMy, hMy1, hMy2, hXy, hXy1, hXy2, hey, hcy⟩ := norm_spec hdy
  obtain ⟨hord1, hord2⟩ := norm_order hxy hMx1 hMx2 hMy1 hMy2 hcx hcy
  rw [addOrdered_eq, and_signBit, sub_flag,
    addNormalized_eq _ _ hMx hMx1 hMx2 hMy hMy1 hMy2 hXx hXy hord1 hord2 (by omega) (by omega)
      (norm_granular hex) (norm_granular hey)]
  simp only
  generalize hk : (ex + 1075 - u - (ey + 1075 - v)).toNat = k
  have hle : 8 * (my * 2 ^ v) ≤ 8 * (mx * 2 ^ u) * 2 ^ k := by
    by_cases hk0 : k = 0
    · subst hk0; have := hord2 (by omega); simp; omega
    · have : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ k by omega); simpa using this
      have : 8 * (mx * 2 ^ u) * 2 ≤ 8 * (mx * 2 ^ u) * 2 ^ k := Nat.mul_le_mul_left _ this
      omega
  rw [add_finite_eq hdx hdy (min ex ey - (ey + 1075 - v - 1078)).toNat _ _ ?_ ?_ hle]
  · rw [show min ex ey - (((min ex ey - (ey + 1075 - v - 1078)).toNat : Nat) : Int) =
      ey + 1075 - v - 1078 by omega]
  · rw [pow_shuffle', pow_shuffle]; congr 2; omega
  · rw [pow_shuffle', show 8 * (my * 2 ^ v) = my * 2 ^ (v + 3) by
      rw [Nat.pow_add, show 2 ^ 3 = 8 from rfl, Nat.mul_comm 8, Nat.mul_assoc]]
    congr 2; omega

/-- The model's finite sum is commutative. -/
theorem add_comm_finite {a b : BitVec 64} {sa sb : Bool} {ma mb : Nat} {ea eb : Int}
    (hda : decode a = .finite sa ma ea) (hdb : decode b = .finite sb mb eb) :
    add a b = add b a := by
  unfold add
  rw [hda, hdb]
  simp only
  rw [Int.min_comm ea eb, Int.add_comm]

/-- **Two finite nonzero operands.** -/
theorem addFinite_eq {a b : BitVec 64} {ma mb : Nat} {ea eb : Int}
    (hda : decode a = .finite (Ieee754.Binary64.sign a) ma ea)
    (hdb : decode b = .finite (Ieee754.Binary64.sign b) mb eb) :
    addFinite a b = add a b := by
  unfold addFinite
  by_cases h : a &&& absMask < b &&& absMask
  · rw [ite_eq_left h, add_comm_finite hda hdb]
    rw [BitVec.lt_def, Divdf3.toNat_absMask, Divdf3.toNat_absMask] at h
    exact addOrdered_eq_add hdb hda (by omega)
  · rw [ite_eq_right h]
    rw [BitVec.lt_def, Divdf3.toNat_absMask, Divdf3.toNat_absMask] at h
    exact addOrdered_eq_add hda hdb (by omega)

end Builtins.Float.Adddf3
