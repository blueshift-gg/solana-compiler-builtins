import Builtins.Float.Muldf3.Bits
import Builtins.Float.Muldf3.Wide

/-!
# `__muldf3`, layer 2: the finite product (proved)

`muldf3Core_eq`: for operands normalized as `Ma = ma·2^ua`, `Mb = mb·2^ub` in
`[2^52, 2^53)` (the significand registers or-ed with the implicit bit) and an exponent
register `aExp + bExp + scale` holding `Xa + Xb` with `Xa = ea + 1075 - ua` (likewise
`b`), `muldf3Core` returns the model's `roundExact (ma·mb) (ea + eb)`.

* `wideMul_spec`: the 128-bit product is `P = Ma·Mb·2^11 ∈ [2^115, 2^117)`, so its high
  word is in `[2^51, 2^53)`.
* High word at or above `2^52`: the significand pair is `P` itself (leading bit 116) at
  biased exponent `Xa + Xb - 1022`; otherwise the pair shifted left by one, `2P`, carrying
  bit 63 of the low word into the high word, at `Xa + Xb - 1023`.
* `muldf3Round_eq` (`Pack.lean`) rounds either at exponent `E - 1139`, and
  `roundExact_mul_pow` drops the extra factors `2^11`/`2^12` and `2^(ua + ub)`.
-/

namespace Builtins.Float.Muldf3

open Ieee754.Binary64

set_option maxRecDepth 4000

/-- Bit 52 of a number below `2^53` is set iff the number is at least `2^52`. -/
theorem and_bit52_eq_zero (x : BitVec 64) (hx : x.toNat < 2 ^ 53) :
    (x &&& 0x10000000000000#64 = 0#64) ↔ x.toNat < 2 ^ 52 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
    and_two_pow_eq, BitVec.toNat_zero, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x.toNat < 2 ^ 52
  · rw [decide_eq_false (by rw [Nat.div_eq_of_lt h]; decide)]; simp [h]
  · rw [decide_eq_true (by omega)]; simp [h]

/-- The two binades of the product's high word. -/
theorem hi_bounds {hi lo Q : Nat} (hlo : lo < 2 ^ 64) (hw : hi * 2 ^ 64 + lo = Q * 2 ^ 11)
    (h1 : 2 ^ 104 ≤ Q) (h2 : Q < 2 ^ 106) : 2 ^ 51 ≤ hi ∧ hi < 2 ^ 53 := by
  omega

/-- The normalized pair when the high word is below `2^52`: shift left by one. -/
theorem shifted_pair (hi lo : Nat) :
    (2 * hi + lo / 2 ^ 63) * 2 ^ 64 + 2 * lo % 2 ^ 64 = 2 * (hi * 2 ^ 64 + lo) := by
  omega

/-- The value of a 128-bit pair (kept opaque so that `omega` does not see 128-bit facts). -/
def pairVal (hi lo : BitVec 64) : Nat := hi.toNat * 2 ^ 64 + lo.toNat

/-- **The finite product.** -/
theorem muldf3Core_eq (sg : Bool) (aExp bExp : BitVec 64) (op : Operands)
    {ma mb ua ub : Nat} {ea eb : Int}
    (hA1 : op.aSig.toNat < 2 ^ 53) (hA2 : op.aSig.toNat ||| 2 ^ 52 = ma * 2 ^ ua)
    (hMa1 : 2 ^ 52 ≤ ma * 2 ^ ua) (hMa2 : ma * 2 ^ ua < 2 ^ 53)
    (hB1 : op.bSig.toNat < 2 ^ 53) (hB2 : op.bSig.toNat ||| 2 ^ 52 = mb * 2 ^ ub)
    (hMb1 : 2 ^ 52 ≤ mb * 2 ^ ub) (hMb2 : mb * 2 ^ ub < 2 ^ 53)
    (hX : (bExp + aExp + op.scale).toInt = (ea + 1075 - ua) + (eb + 1075 - ub))
    (hXa1 : -51 ≤ ea + 1075 - ua) (hXa2 : ea + 1075 - ua ≤ 2046)
    (hXb1 : -51 ≤ eb + 1075 - ub) (hXb2 : eb + 1075 - ub ≤ 2046) :
    muldf3Core aExp bExp (BitVec.ofNat 64 (signBit sg)) op = roundExact sg (ma * mb) (ea + eb) := by
  -- the model's significand `ma·mb`, scaled to `Ma·Mb`
  rw [← roundExact_mul_pow sg (ma * mb) (ea + eb) (ua + ub),
    show ma * mb * 2 ^ (ua + ub) = ma * 2 ^ ua * (mb * 2 ^ ub) by
      rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_left_comm],
    show ea + eb - ((ua + ub : Nat) : Int) =
      ((ea + 1075 - ua) + (eb + 1075 - ub)) - 2150 by push_cast; omega]
  have hQ1 : 2 ^ 104 ≤ ma * 2 ^ ua * (mb * 2 ^ ub) :=
    (show 2 ^ 104 = 2 ^ 52 * 2 ^ 52 by decide) ▸ Nat.mul_le_mul hMa1 hMb1
  have hQ2 : ma * 2 ^ ua * (mb * 2 ^ ub) < 2 ^ 106 :=
    (show 2 ^ 106 = 2 ^ 53 * 2 ^ 53 by decide) ▸ Nat.mul_lt_mul'' hMa2 hMb2
  obtain ⟨hw, htop⟩ := wideMul_spec op.aSig op.bSig hA1 hB1
  rw [hA2, hB2, ← Nat.mul_assoc] at hw
  generalize ma * 2 ^ ua * (mb * 2 ^ ub) = Q at hQ1 hQ2 hw ⊢
  have hXr1 : -102 ≤ (ea + 1075 - ua) + (eb + 1075 - ub) := by omega
  have hXr2 : (ea + 1075 - ua) + (eb + 1075 - ub) ≤ 4092 := by omega
  generalize (ea + 1075 - ua) + (eb + 1075 - ub) = X at hX hXr1 hXr2 ⊢
  clear hA2 hB2 hMa1 hMa2 hMb1 hMb2 hXa1 hXa2 hXb1 hXb2
  unfold muldf3Core
  simp only
  generalize wideMul op.aSig op.bSig = w at hw htop
  have hlo := w.lo.isLt
  obtain ⟨hh1, hh2⟩ := hi_bounds hlo hw hQ1 hQ2
  -- (`omega` stalls with the 128-bit facts in context: hide the pair's value)
  clear hQ1 hQ2
  replace hw : pairVal w.hi w.lo = Q * 2 ^ 11 := hw
  generalize bExp + aExp + op.scale = e at hX
  -- the exponent facts, derived before `hE` (with `hE` in context `omega` stalls)
  have x1 : -1200 ≤ X - 1023 := by omega
  have x2 : X - 1023 ≤ 4200 := by omega
  have x3 : -1200 ≤ X - 1022 := by omega
  have x4 : X - 1022 ≤ 4200 := by omega
  have x5 : X - 1023 - 1139 = (X - 2150) - ((12 : Nat) : Int) := by omega
  have x6 : X - 1022 - 1139 = (X - 2150) - ((11 : Nat) : Int) := by omega
  by_cases hb : w.hi.toNat < 2 ^ 52
  · rw [ite_eq_left ((and_bit52_eq_zero w.hi (by omega)).2 hb)]
    have hE : (e + 0xfffffffffffffc01#64).toInt = X - 1023 := by
      have hc : (0xfffffffffffffc01#64).toInt = -1023 := rfl
      rw [toInt_add_const hX _ (by omega) (by omega) (by rw [hc]; decide) (by rw [hc]; decide), hc]
      omega
    have hH : ((w.hi <<< 1) ||| (w.loTop >>> 63)).toNat = 2 * w.hi.toNat + w.lo.toNat / 2 ^ 63 := by
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, htop, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
        ← Nat.shiftLeft_add_eq_or_of_lt (show w.lo.toNat / 2 ^ 63 < 2 ^ 1 by omega),
        Nat.shiftLeft_eq]
      omega
    have hL : (w.lo <<< 1).toNat = 2 * w.lo.toNat % 2 ^ 64 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
    have y1 : 2 ^ 52 ≤ ((w.hi <<< 1) ||| (w.loTop >>> 63)).toNat := by
      clear hE; rw [hH]; omega
    have y2 : ((w.hi <<< 1) ||| (w.loTop >>> 63)).toNat < 2 ^ 53 := by
      clear hE; rw [hH]; omega
    rw [muldf3Round_eq sg (H := (w.hi <<< 1) ||| (w.loTop >>> 63)) (Lo := w.lo <<< 1) hE
        x1 x2 y1 y2,
      hH, hL, shifted_pair, show w.hi.toNat * 2 ^ 64 + w.lo.toNat = pairVal w.hi w.lo from rfl, hw, show 2 * (Q * 2 ^ 11) = Q * 2 ^ 12 by clear hE; omega,
      x5,
      roundExact_mul_pow]
  · rw [ite_eq_right (mt (and_bit52_eq_zero w.hi (by omega)).1 hb)]
    have hE : (e + 0xfffffffffffffc02#64).toInt = X - 1022 := by
      have hc : (0xfffffffffffffc02#64).toInt = -1022 := rfl
      rw [toInt_add_const hX _ (by omega) (by omega) (by rw [hc]; decide) (by rw [hc]; decide), hc]
      omega
    rw [muldf3Round_eq sg (H := w.hi) (Lo := w.lo) hE x3 x4 (Nat.le_of_not_lt hb) hh2,
      show w.hi.toNat * 2 ^ 64 + w.lo.toNat = pairVal w.hi w.lo from rfl, hw,
      x6,
      roundExact_mul_pow]

end Builtins.Float.Muldf3
