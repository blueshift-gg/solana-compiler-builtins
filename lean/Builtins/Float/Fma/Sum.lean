import Builtins.Float.Fma.Norm

/-!
# `fma`, layer 2: the 128-bit sum

`fma_sum_eq`: `fmaSum ph pl qh ql e sg` (`Builtins/Float/Fma/Impl.lean`) adds or subtracts
the aligned `P = ph·2^64 + pl` and `Q = qh·2^64 + ql` (both below `2^125`) as the sign word
`sg = fmaSgWord sp sc` says (the product's sign bit, and bit 0 set when `z`'s sign `sc`
differs), and rounds the signed sum `Z = ±P ± Q` at `e - 1147` (`+0` for `Z = 0`): the
carry and borrow between the words, and the negation of a negative difference, are exact.
-/

namespace Builtins.Float.Fma

open Ieee754
open Ieee754.Binary64 (signed)

-- `omega` certificates with 128-bit constants nest deeply.
set_option maxRecDepth 200000

/-- The sign word: the product's sign bit `sp`, and bit 0 set when `z`'s sign `sc` differs. -/
def fmaSgWord (sp sc : Bool) : BitVec 64 := sgBits64 sp ||| (if sp = sc then 0#64 else 1#64)

theorem fma_sgWord_and1 (sp sc : Bool) : (fmaSgWord sp sc &&& 1#64 = 0#64) ↔ sp = sc := by
  cases sp <;> cases sc <;> decide

theorem fma_sgWord_same (sp : Bool) : fmaSgWord sp sp = sgBits64 sp := by
  cases sp <;> decide

theorem fma_sgWord_dec (sp : Bool) : fmaSgWord sp (!sp) + 0xffffffffffffffff#64 = sgBits64 sp := by
  cases sp <;> decide

theorem fma_sgWord_neg (sp : Bool) :
    fmaSgWord sp (!sp) + 0x7fffffffffffffff#64 = sgBits64 (!sp) := by
  cases sp <;> decide

theorem fma_signed_natAbs (σ : Bool) (n : Nat) : (signed σ n).natAbs = n := by
  cases σ <;> simp [signed]

theorem fma_signed_neg (σ : Bool) {n : Nat} (h : n ≠ 0) : decide (signed σ n < 0) = σ := by
  cases σ <;> simp [signed] <;> omega

theorem fma_signed_eq_zero (σ : Bool) (n : Nat) : signed σ n = 0 ↔ n = 0 := by
  cases σ <;> simp [signed]

/-- The 128-bit sum of two values below `2^125`. -/
theorem fma_add128 (ph pl qh ql : BitVec 64) :
    (qh + ph + (if ql + pl < ql then 1#64 else 0#64)).toNat * 2 ^ 64 + (ql + pl).toNat =
      (ph.toNat * 2 ^ 64 + pl.toNat + (qh.toNat * 2 ^ 64 + ql.toNat)) % 2 ^ 128 := by
  have hc : (if ql + pl < ql then 1#64 else 0#64).toNat = (ql.toNat + pl.toNat) / 2 ^ 64 := by
    split <;> rename_i h <;> bv_omega
  have := ph.isLt; have := pl.isLt; have := qh.isLt; have := ql.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hc]
  omega

/-- The 128-bit difference `P - Q`, as two words. -/
theorem fma_sub128 (ph pl qh ql : BitVec 64) :
    (ph - qh - (if pl < ql then 1#64 else 0#64)).toNat * 2 ^ 64 + (pl - ql).toNat =
      (ph.toNat * 2 ^ 64 + pl.toNat + (2 ^ 128 - (qh.toNat * 2 ^ 64 + ql.toNat))) % 2 ^ 128 := by
  have hb : (if pl < ql then 1#64 else 0#64).toNat = if pl.toNat < ql.toNat then 1 else 0 := by
    split <;> rename_i h <;> simp only [BitVec.lt_def] at h <;> simp [h]
  have := ph.isLt; have := pl.isLt; have := qh.isLt; have := ql.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, hb]
  split <;> omega

/-- The 128-bit negation `2^128 - (sh·2^64 + sl)` of a nonzero pair. -/
theorem fma_neg128 (sh sl : BitVec 64) :
    ((sh ^^^ 0xffffffffffffffff#64) + (if sl = 0#64 then 1#64 else 0#64)).toNat * 2 ^ 64 +
        (-sl).toNat =
      (2 ^ 128 - (sh.toNat * 2 ^ 64 + sl.toNat)) % 2 ^ 128 := by
  have hx : (sh ^^^ 0xffffffffffffffff#64).toNat = 2 ^ 64 - 1 - sh.toNat := by
    rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
      BitVec.xor_allOnes, BitVec.toNat_not]
  have := sh.isLt; have := sl.isLt
  have hz : (if sl = 0#64 then 1#64 else 0#64).toNat = if sl.toNat = 0 then 1 else 0 := by
    by_cases h : sl = 0#64
    · subst h; rfl
    · have : sl.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq h')
      rw [ite_eq_right h, ite_eq_right this]; rfl
  rw [BitVec.toNat_add, hx, hz, BitVec.toNat_neg]
  split <;> omega

/-- **The sum.** `fmaSum` of `P` and `Q` (below `2^125`) under the sign word of `sp`, `sc`
is the rounding of `Z = ±P ± Q` at `e - 1147`, `+0` for `Z = 0`. -/
theorem fma_sum_eq (ph pl qh ql e : BitVec 64) (sp sc : Bool) (P Q : Nat)
    (hPv : ph.toNat * 2 ^ 64 + pl.toNat = P) (hQv : qh.toNat * 2 ^ 64 + ql.toNat = Q)
    (hP : P < 2 ^ 125) (hQ : Q < 2 ^ 125) (hb1 : -3400 ≤ e.toInt) (hb2 : e.toInt ≤ 3400) :
    fmaSum ph pl qh ql e (fmaSgWord sp sc) =
      if signed sp P + signed sc Q = 0 then 0#64
      else Binary64.roundExact (decide (signed sp P + signed sc Q < 0))
        (signed sp P + signed sc Q).natAbs (e.toInt - 1147) := by
  unfold fmaSum
  by_cases hs : sp = sc
  · subst hs
    rw [ite_eq_left ((fma_sgWord_and1 sp sp).2 rfl), fma_sgWord_same]
    have hadd := fma_add128 ph pl qh ql
    rw [hPv, hQv, Nat.mod_eq_of_lt (by omega)] at hadd
    have hsh : (qh + ph + (if ql + pl < ql then 1#64 else 0#64)).toNat < 2 ^ 62 := by
      have := (ql + pl).isLt; omega
    rw [fma_norm_eq sp _ _ e hsh hb1 hb2, hadd]
    have hZ : signed sp P + signed sp Q = signed sp (P + Q) := by
      cases sp <;> simp [signed] <;> omega
    rw [hZ]
    by_cases h0 : P + Q = 0
    · rw [ite_eq_left h0, ite_eq_left ((fma_signed_eq_zero sp _).2 h0)]
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 ((fma_signed_eq_zero sp _).1 h)),
        fma_signed_natAbs, fma_signed_neg sp h0]
  · have hsc : sc = !sp := by cases sp <;> cases sc <;> simp_all
    subst hsc
    rw [ite_eq_right (fun h => hs ((fma_sgWord_and1 sp (!sp)).1 h))]
    simp only []
    have hsub := fma_sub128 ph pl qh ql
    rw [hPv, hQv] at hsub
    generalize hsh : ph - qh - (if pl < ql then 1#64 else 0#64) = sh at hsub
    generalize hsl : pl - ql = sl at hsub
    have hsh' := sh.isLt
    have hsl' := sl.isLt
    by_cases hlt : Q ≤ P
    · -- `P - Q ≥ 0`: no negation
      rw [show P + (2 ^ 128 - Q) = (P - Q) + 2 ^ 128 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hsub
      have hpos : sh.slt 0#64 = false := by
        rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond]
        simp only [decide_eq_false_iff_not]
        split <;> simp <;> omega
      rw [hpos]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [fma_sgWord_dec, fma_norm_eq sp _ _ e (by omega) hb1 hb2, hsub]
      have hZ : signed sp P + signed (!sp) Q = signed sp (P - Q) := by
        cases sp <;> simp [signed] <;> omega
      rw [hZ]
      by_cases h0 : P - Q = 0
      · rw [ite_eq_left h0, ite_eq_left ((fma_signed_eq_zero sp _).2 h0)]
      · rw [ite_eq_right h0, ite_eq_right (fun h => h0 ((fma_signed_eq_zero sp _).1 h)),
          fma_signed_natAbs, fma_signed_neg sp h0]
    · -- `P < Q`: the difference wraps; negated, `Q - P` under `z`'s sign
      rw [show P + (2 ^ 128 - Q) = 2 ^ 128 - (Q - P) by omega,
        Nat.mod_eq_of_lt (by omega)] at hsub
      have hneg : sh.slt 0#64 = true := by
        rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond]
        simp only [decide_eq_true_eq]
        split <;> simp <;> omega
      rw [hneg]
      simp only [↓reduceIte]
      have hn := fma_neg128 sh sl
      rw [hsub, show 2 ^ 128 - (2 ^ 128 - (Q - P)) = Q - P by omega,
        Nat.mod_eq_of_lt (by omega)] at hn
      have hnh : ((sh ^^^ 0xffffffffffffffff#64) + (if sl = 0#64 then 1#64 else 0#64)).toNat <
          2 ^ 62 := by
        have := (-sl).isLt; omega
      rw [fma_sgWord_neg, fma_norm_eq (!sp) _ _ e hnh hb1 hb2, hn]
      have hZ : signed sp P + signed (!sp) Q = signed (!sp) (Q - P) := by
        cases sp <;> simp [signed] <;> omega
      have h0 : Q - P ≠ 0 := by omega
      rw [hZ, ite_eq_right h0, ite_eq_right (fun h => h0 ((fma_signed_eq_zero _ _).1 h)),
        fma_signed_natAbs, fma_signed_neg _ h0]

end Builtins.Float.Fma
