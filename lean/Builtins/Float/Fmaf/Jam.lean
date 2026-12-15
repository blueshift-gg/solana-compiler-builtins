import Builtins.Float.Fmaf.Impl
import Builtins.Float.Fmaf.Round
import Builtins.Float.F32Conv

/-!
# `fmaf`, layer 2: the sticky shift

`fmafJam v d` (`Builtins/Float/Fmaf/Impl.lean`) shifts `v` right by `d`, capped at 63, and
ORs the bits shifted out into the last bit: `fmaf_jam_toNat` says it is `fmafJamN v d`,
`v / 2^d` with its last bit set when `v mod 2^d ≠ 0`, for any `d` (`v < 2^63`, so the cap
changes nothing).

`fmaf_jam_round`: an operand `b` (even) plus or minus the shifted `v` rounds as the exact
`b·2^k ± v` does. Either no bit was lost (the sum is exact, scaled by `2^k`), or the result
`S` is odd and the exact value lies strictly between `(S - 1)·2^k` and `(S + 1)·2^k`, which
rounds as `S` (`fmaf_rx_sandwich`) as long as `|S| ≥ 2^25` or the exponent of `S`'s last
bit is at most `-151`.
-/

namespace Builtins.Float.Fmaf

open Ieee754
open Ieee754.Binary64 (signed)
open Builtins.Float.Muldf3 (shl shr)

/-- `v / 2^k` with its last bit set when bits were lost (`v mod 2^k ≠ 0`). -/
def fmafJamN (v k : Nat) : Nat := v / 2 ^ k ||| (if v % 2 ^ k = 0 then 0 else 1)

/-- Nothing lost: the quotient. -/
theorem fmafJamN_exact {v k : Nat} (h : v % 2 ^ k = 0) : fmafJamN v k * 2 ^ k = v := by
  unfold fmafJamN
  rw [ite_eq_left h, Nat.or_zero]
  have := Nat.div_add_mod v (2 ^ k)
  rw [h, Nat.add_zero] at this
  rw [Nat.mul_comm]; exact this

/-- Bits lost: the result is odd, and `v` lies strictly between its neighbours times `2^k`. -/
theorem fmafJamN_lossy {v k : Nat} (h : v % 2 ^ k ≠ 0) :
    fmafJamN v k % 2 = 1 ∧ (fmafJamN v k - 1) * 2 ^ k < v ∧ v < (fmafJamN v k + 1) * 2 ^ k ∧
      v / 2 ^ k ≤ fmafJamN v k ∧ fmafJamN v k ≤ v / 2 ^ k + 1 := by
  unfold fmafJamN
  rw [ite_eq_right h, or_one_eq]
  have hdm := Nat.div_add_mod v (2 ^ k)
  have hlt := Nat.mod_lt v (Nat.two_pow_pos k)
  generalize v / 2 ^ k = q at *
  generalize v % 2 ^ k = r at *
  subst hdm
  generalize ht : 2 ^ k = t at *
  have hqt : 2 ^ k * q = q * t := by rw [ht, Nat.mul_comm]
  rw [Nat.mul_comm t q]
  have h2 : q % 2 = 0 ∨ q % 2 = 1 := by omega
  rcases h2 with h2 | h2
  · rw [h2, show q + (1 - 0) - 1 = q by omega, show q + (1 - 0) + 1 = q + 1 + 1 by omega,
      Nat.add_mul, Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hq1 : 1 ≤ q := by omega
    have hm : (q - 1) * t = q * t - t := by rw [Nat.sub_mul, Nat.one_mul]
    have hle : t ≤ q * t := Nat.le_mul_of_pos_left _ (by omega)
    rw [h2, show q + (1 - 1) - 1 = q - 1 by omega, show q + (1 - 1) + 1 = q + 1 by omega, hm,
      Nat.add_mul, Nat.one_mul]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Past every bit of `v < 2^63`, the shift by `d ≥ 63` is the shift by 63. -/
theorem fmafJamN_cap {v d : Nat} (hv : v < 2 ^ 63) (hd : 63 ≤ d) : fmafJamN v d = fmafJamN v 63 := by
  have h1 : v < 2 ^ d := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hd)
  unfold fmafJamN
  rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hv]

/-- `2^k - 1` as the bytecode computes it: `(-1 << k) ^ -1`. -/
theorem fmaf_mask_toNat (k : BitVec 64) (hk : k.toNat < 64) :
    (shl 0xffffffffffffffff#64 k ^^^ 0xffffffffffffffff#64).toNat = 2 ^ k.toNat - 1 := by
  have hp := Nat.two_pow_pos k.toNat
  have hkb : 2 ^ k.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl]
  have hsh : (shl (BitVec.allOnes 64) k).toNat = 2 ^ 64 - 2 ^ k.toNat := by
    simp only [shl, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hk, BitVec.toNat_allOnes,
      Nat.shiftLeft_eq]
    generalize 2 ^ k.toNat = t at hp hkb ⊢
    have : (2 ^ 64 - 1) * t = 2 ^ 64 * (t - 1) + (2 ^ 64 - t) := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub, Nat.mul_one]
      have : 2 ^ 64 ≤ 2 ^ 64 * t := Nat.le_mul_of_pos_right _ hp
      omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.xor_allOnes, BitVec.toNat_not, hsh]
  omega

/-- The bytecode's sticky shift. -/
theorem fmaf_jam_toNat (v d : BitVec 64) (hv : v.toNat < 2 ^ 63) :
    (fmafJam v d).toNat = fmafJamN v.toNat d.toNat := by
  unfold fmafJam
  generalize hk : (if d < 0x3f#64 then d else 0x3f#64) = k
  have hkv : k.toNat = min d.toNat 63 := by
    rw [← hk]; split <;> bv_omega
  have hk64 : k.toNat < 64 := by omega
  have hmask : (shl 0xffffffffffffffff#64 k ^^^ 0xffffffffffffffff#64).toNat = 2 ^ k.toNat - 1 :=
    fmaf_mask_toNat k hk64
  have hp := Nat.two_pow_pos k.toNat
  have hkb : 2 ^ k.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hand : (v &&& (shl 0xffffffffffffffff#64 k ^^^ 0xffffffffffffffff#64)).toNat = v.toNat % 2 ^ k.toNat := by
    rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
  have hmr := Nat.mod_lt v.toNat hp
  have hsum : ((v &&& (shl 0xffffffffffffffff#64 k ^^^ 0xffffffffffffffff#64)) +
      (shl 0xffffffffffffffff#64 k ^^^ 0xffffffffffffffff#64)).toNat =
      v.toNat % 2 ^ k.toNat + (2 ^ k.toNat - 1) := by
    rw [BitVec.toNat_add, hand, hmask]; omega
  have hst : (v.toNat % 2 ^ k.toNat + (2 ^ k.toNat - 1)) / 2 ^ k.toNat =
      if v.toNat % 2 ^ k.toNat = 0 then 0 else 1 := by
    split
    · rename_i h; rw [h, Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [shr, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hk64, BitVec.toNat_or, hsum,
    Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hst, Nat.or_comm]
  by_cases hd : d.toNat ≤ 63
  · rw [show k.toNat = d.toNat by omega]; rfl
  · rw [show k.toNat = 63 by omega, fmafJamN_cap hv (by omega)]; rfl

/-! ## Rounding the sum with a sticky shift -/

theorem fmaf_natAbs_eq (i : Int) : (i.natAbs : Int) = if 0 ≤ i then i else -i := by
  split
  · exact Int.natAbs_of_nonneg (by omega)
  · exact Int.ofNat_natAbs_of_nonpos (by omega)

theorem fmaf_signed_eq (s : Bool) (n : Nat) : signed s n = if s then -(n : Int) else n := rfl

/-- A value `V` within `t` of `S·t` (`S ≠ 0`): the same sign, and `|V|` strictly between
`(|S| - 1)·t` and `(|S| + 1)·t`. -/
theorem fmaf_sandwich_int (V S : Int) (t : Nat) (_ht : 0 < t) (hS : S ≠ 0)
    (h1 : V - S * t < t) (h2 : S * t - V < t) :
    decide (V < 0) = decide (S < 0) ∧ V ≠ 0 ∧ (S.natAbs - 1) * t < V.natAbs ∧
      V.natAbs < (S.natAbs + 1) * t := by
  have hA := fmaf_natAbs_eq S
  have hV := fmaf_natAbs_eq V
  have hA1 : 1 ≤ S.natAbs := by omega
  have hle : t ≤ S.natAbs * t := Nat.le_mul_of_pos_left _ (by omega)
  have hm : (S.natAbs - 1) * t = S.natAbs * t - t := by rw [Nat.sub_mul, Nat.one_mul]
  have hp : (S.natAbs + 1) * t = S.natAbs * t + t := by rw [Nat.add_mul, Nat.one_mul]
  have hSt : S * t = if 0 ≤ S then ((S.natAbs * t : Nat) : Int) else -((S.natAbs * t : Nat) : Int) := by
    push_cast
    split
    · rw [Int.natAbs_of_nonneg (by omega)]
    · rw [Int.ofNat_natAbs_of_nonpos (by omega), Int.neg_mul, Int.neg_neg]
  rw [hm, hp]
  generalize S.natAbs * t = P at hle hSt ⊢
  split at hSt <;> split at hA <;> split at hV <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (simp only [decide_eq_decide]; omega) | omega

/-- The sum `S = ±b ± fmafJamN v k` (at the exponent `E`) against the exact `V = ±b·2^k ± v`
(at `E - k`): both zero or neither, with the same sign and the same rounding, when bits lost
leave `|S| ≥ 2^25` or `E ≤ -151`. -/
theorem fmaf_jam_round (σb σv : Bool) (b v k : Nat) (E : Int) (hb : b % 2 = 0)
    (hsafe : v % 2 ^ k ≠ 0 → 2 ^ 25 + fmafJamN v k ≤ b ∨ E ≤ -151) :
    (signed σb b + signed σv (fmafJamN v k) = 0 ↔ signed σb (b * 2 ^ k) + signed σv v = 0) ∧
    (signed σb b + signed σv (fmafJamN v k) ≠ 0 →
      Binary32.roundExact (decide (signed σb b + signed σv (fmafJamN v k) < 0))
          (signed σb b + signed σv (fmafJamN v k)).natAbs E =
        Binary32.roundExact (decide (signed σb (b * 2 ^ k) + signed σv v < 0))
          (signed σb (b * 2 ^ k) + signed σv v).natAbs (E - k)) := by
  have hp := Nat.two_pow_pos k
  have hsg : ∀ (σ : Bool) (n m : Nat), signed σ (n * m) = signed σ n * (m : Int) := by
    intro σ n m; cases σ <;> simp [signed, Int.neg_mul]
  by_cases hl : v % 2 ^ k = 0
  · -- exact: `V = S·2^k`
    have hj := fmafJamN_exact hl
    generalize fmafJamN v k = J at hj ⊢
    subst hj
    have hV : signed σb (b * 2 ^ k) + signed σv (J * 2 ^ k) =
        (signed σb b + signed σv J) * ((2 ^ k : Nat) : Int) := by
      rw [hsg, hsg, Int.add_mul]
    rw [hV]
    generalize signed σb b + signed σv J = S
    have ht : (0 : Int) < ((2 ^ k : Nat) : Int) := by omega
    refine ⟨⟨fun h => by rw [h, Int.zero_mul], fun h => ?_⟩, fun hS => ?_⟩
    · rcases Int.mul_eq_zero.mp h with h | h
      · exact h
      · omega
    · have hsign : decide (S * ((2 ^ k : Nat) : Int) < 0) = decide (S < 0) := by
        simp only [decide_eq_decide]
        constructor
        · intro h
          by_cases hn : S < 0
          · exact hn
          · exact absurd h (Int.not_lt.mpr (Int.mul_nonneg (by omega) (by omega)))
        · intro h; exact Int.mul_neg_of_neg_of_pos h ht
      rw [hsign, Int.natAbs_mul, Int.natAbs_natCast, fmaf_rx_mul_pow]
  · -- bits lost: `S` odd, `V` within `2^k` of `S·2^k`
    obtain ⟨hodd, hlo, hhi, -, -⟩ := fmafJamN_lossy hl
    generalize hJ : fmafJamN v k = J at hodd hlo hhi hsafe ⊢
    have hS0 : signed σb b + signed σv J ≠ 0 := by
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hJ1 : 1 ≤ J := by omega
    have hlo' : J * 2 ^ k - 2 ^ k < v := by rw [Nat.sub_mul, Nat.one_mul] at hlo; exact hlo
    have hhi' : v < J * 2 ^ k + 2 ^ k := by rw [Nat.add_mul, Nat.one_mul] at hhi; exact hhi
    have hle : 2 ^ k ≤ J * 2 ^ k := Nat.le_mul_of_pos_left _ hJ1
    have hc1 : (signed σb (b * 2 ^ k) + signed σv v) - (signed σb b + signed σv J) * ((2 ^ k : Nat) : Int)
        < ((2 ^ k : Nat) : Int) := by
      rw [Int.add_mul, ← hsg, ← hsg]
      generalize J * 2 ^ k = P at hlo' hhi' hle ⊢
      generalize b * 2 ^ k = Q
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    have hc2 : (signed σb b + signed σv J) * ((2 ^ k : Nat) : Int) - (signed σb (b * 2 ^ k) + signed σv v)
        < ((2 ^ k : Nat) : Int) := by
      rw [Int.add_mul, ← hsg, ← hsg]
      generalize J * 2 ^ k = P at hlo' hhi' hle ⊢
      generalize b * 2 ^ k = Q
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    obtain ⟨hsign, hV0, hX1, hX2⟩ := fmaf_sandwich_int _ _ _ hp hS0 hc1 hc2
    refine ⟨⟨fun h => absurd h hS0, fun h => absurd h hV0⟩, fun _ => ?_⟩
    rw [hsign]
    have hSodd : (signed σb b + signed σv J).natAbs % 2 = 1 := by
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    symm
    apply fmaf_rx_sandwich _ E hSodd hX1 hX2
    rcases hsafe hl with h | h
    · left
      cases σb <;> cases σv <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> omega
    · right; exact h

end Builtins.Float.Fmaf
