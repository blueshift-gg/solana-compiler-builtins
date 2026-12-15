import Ieee754.Binary32
import Builtins.Float.Round
import Builtins.Float.Divdf3.RoundExtra

/-!
# `fmaf`, layer 2: rounding lemmas for the binary32 model

Facts about `Ieee754.Binary32.roundExact` that the `fmaf` proof needs, over `Nat`, with no
reference to bytecode:

* `fmaf_rx_eq_roundMant` unfolds `roundExact` through the format-free `roundMant`
  (`Builtins/Float/Round.lean`); `fmaf_rx_mul_pow`: scaling the significand by `2^j` and
  the exponent by `-j` changes nothing.
* `fmaf_rx_sandwich`: a value strictly between `(S - 1)·2^d` and `(S + 1)·2^d`, `S` odd,
  rounds as `S·2^d` does, once the rounding point lies two places above `2^d`
  (`2^25 ≤ S`, or the exponent of `S`'s last bit at most `-151`, below every binary32
  ulp). This is why `fmaf`'s sticky bit (the shifted-out bits ORed into the last bit) is
  exact: the shifted operand's sum is such an `S`.
* `fmaf_rx_normal`, `fmaf_rx_over`, `fmaf_rx_sub`: `roundExact` of a significand
  `n ∈ [2^61, 2^62)` by the binade of the result, as the bytecode rounds it: 38 bits off
  and the biased exponent `be` added for a normal result (a carry rolling into the
  exponent field, up to `+∞`), `±∞` from `be = 255`, `39 - be` bits off for a subnormal
  one.
-/

namespace Builtins.Float.Fmaf

open Ieee754
open Ieee754.Binary64 (shiftRightRNE roundMant log2_eq_of_bounds log2_bounds log2_mul_pow
  roundMant_mul_pow shiftRightRNE_ge shiftRightRNE_le)

/-- `Binary32.roundExact`, through `roundMant`. -/
theorem fmaf_rx_eq_roundMant (s : Bool) (m : Nat) (e : Int) :
    Binary32.roundExact s m e =
      if m = 0 then Binary32.zeroBits s
      else if roundMant m e (Binary32.quantum ((Nat.log2 m : Int) + e)) = 2 ^ 24 then
        Binary32.pack s (2 ^ 23) (Binary32.quantum ((Nat.log2 m : Int) + e) + 1)
      else Binary32.pack s (roundMant m e (Binary32.quantum ((Nat.log2 m : Int) + e)))
        (Binary32.quantum ((Nat.log2 m : Int) + e)) := rfl

/-- Scaling the exact significand by `2^j` and the exponent by `-j` does not change the
rounded value. -/
theorem fmaf_rx_mul_pow (s : Bool) (m : Nat) (e : Int) (j : Nat) :
    Binary32.roundExact s (m * 2 ^ j) (e - j) = Binary32.roundExact s m e := by
  by_cases hm : m = 0
  · subst hm; simp [Binary32.roundExact]
  have hm' : m * 2 ^ j ≠ 0 := Nat.mul_ne_zero hm (by have := Nat.two_pow_pos j; omega)
  rw [fmaf_rx_eq_roundMant, fmaf_rx_eq_roundMant, ite_eq_right hm', ite_eq_right hm,
    log2_mul_pow hm]
  have hq : (((Nat.log2 m + j : Nat) : Int) + (e - j)) = (Nat.log2 m : Int) + e := by
    push_cast; omega
  rw [hq, roundMant_mul_pow]

/-- Two nonzero significands at one exponent with the same quantum and the same rounded
significand round alike. -/
theorem fmaf_rx_congr (s : Bool) {X Y : Nat} (e : Int) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hq : Binary32.quantum ((Nat.log2 X : Int) + e) = Binary32.quantum ((Nat.log2 Y : Int) + e))
    (hm : roundMant X e (Binary32.quantum ((Nat.log2 X : Int) + e)) =
      roundMant Y e (Binary32.quantum ((Nat.log2 Y : Int) + e))) :
    Binary32.roundExact s X e = Binary32.roundExact s Y e := by
  rw [fmaf_rx_eq_roundMant, fmaf_rx_eq_roundMant, ite_eq_right hX, ite_eq_right hY, hm, hq]

/-- `S·2^d` and the values strictly between `(S - 1)·2^d` and `(S + 1)·2^d` (`S` odd) lie
between the same two multiples of `2^(d+1)`. -/
theorem fmaf_div_sandwich {X S d : Nat} (hS : S % 2 = 1) (hlo : (S - 1) * 2 ^ d < X)
    (hhi : X < (S + 1) * 2 ^ d) :
    X / 2 ^ (d + 1) = S / 2 ∧ X % 2 ^ (d + 1) ≠ 0 := by
  have h2 : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
  have e1 : (S - 1) * 2 ^ d = S / 2 * 2 ^ (d + 1) := by
    rw [h2, show S - 1 = S / 2 * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2]
  have e2 : (S + 1) * 2 ^ d = (S / 2 + 1) * 2 ^ (d + 1) := by
    rw [h2, show S + 1 = (S / 2 + 1) * 2 by omega, Nat.mul_assoc, Nat.mul_comm 2]
  rw [e1] at hlo
  rw [e2] at hhi
  have hk := Nat.two_pow_pos (d + 1)
  generalize 2 ^ (d + 1) = k at hlo hhi hk ⊢
  generalize S / 2 = m at hlo hhi ⊢
  have hq : X / k = m := Nat.div_eq_of_lt_le (Nat.le_of_lt hlo) hhi
  refine ⟨hq, ?_⟩
  intro h
  have hdm := Nat.div_add_mod X k
  rw [h, hq, Nat.add_zero, Nat.mul_comm] at hdm
  omega

/-- A value strictly between `(S - 1)·2^d` and `(S + 1)·2^d`, `S` odd, rounds as `S`
(at the exponent `e` of `S`'s last bit) when the rounding point is at least two places
above `2^d`: `2^25 ≤ S` (every binary32 significand has 24 bits), or `e ≤ -151`. -/
theorem fmaf_rx_sandwich (s : Bool) {X S d : Nat} (e : Int) (hS : S % 2 = 1)
    (hlo : (S - 1) * 2 ^ d < X) (hhi : X < (S + 1) * 2 ^ d) (hsafe : 2 ^ 25 ≤ S ∨ e ≤ -151) :
    Binary32.roundExact s X (e - d) = Binary32.roundExact s S e := by
  rw [← fmaf_rx_mul_pow s S e d]
  have hp := Nat.two_pow_pos d
  have hX : X ≠ 0 := by omega
  have hS0 : S ≠ 0 := by omega
  have hY : S * 2 ^ d ≠ 0 := Nat.mul_ne_zero hS0 (by omega)
  obtain ⟨hdiv, hmod⟩ := fmaf_div_sandwich hS hlo hhi
  have hlogY : Nat.log2 (S * 2 ^ d) = Nat.log2 S + d := log2_mul_pow hS0 d
  obtain ⟨hL1, hL2⟩ := log2_bounds hS0
  -- the quantum, the same for both, at least `e + 2`
  have hq : Binary32.quantum ((Nat.log2 X : Int) + (e - d)) =
      Binary32.quantum ((Nat.log2 (S * 2 ^ d) : Int) + (e - d)) ∧
      e + 2 ≤ Binary32.quantum ((Nat.log2 (S * 2 ^ d) : Int) + (e - d)) := by
    rw [hlogY]
    by_cases h1 : S = 1
    · subst h1
      have he : e ≤ -151 := by
        rcases hsafe with h | h
        · exact absurd h (by decide)
        · exact h
      have hXd : X < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      have hlx : Nat.log2 X < d + 1 := (Nat.log2_lt hX).2 hXd
      have h1 : Nat.log2 1 = 0 := by decide
      unfold Binary32.quantum
      rw [h1]
      constructor <;> omega
    · -- `S ≥ 3` odd: `X` is in the binade of `S·2^d`
      have hL0 : 1 ≤ Nat.log2 S := by
        apply (Nat.le_log2 hS0).2; omega
      have hne : S ≠ 2 ^ Nat.log2 S := by
        intro h
        have : 2 ^ Nat.log2 S % 2 = 0 := by
          rw [show Nat.log2 S = (Nat.log2 S - 1) + 1 by omega, Nat.pow_succ]; simp
        omega
      have hlx : Nat.log2 X = Nat.log2 S + d := by
        apply log2_eq_of_bounds
        · rw [Nat.pow_add]
          exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hlo)
        · rw [show Nat.log2 S + d + 1 = (Nat.log2 S + 1) + d by omega, Nat.pow_add]
          exact Nat.lt_of_lt_of_le hhi (Nat.mul_le_mul_right _ (by omega))
      rw [hlx]
      refine ⟨rfl, ?_⟩
      unfold Binary32.quantum
      rcases hsafe with h | h
      · have : 25 ≤ Nat.log2 S := (Nat.le_log2 hS0).2 h
        omega
      · omega
  obtain ⟨hqe, hq2⟩ := hq
  apply fmaf_rx_congr s (e - d) hX hY hqe
  rw [hqe]
  generalize Binary32.quantum ((Nat.log2 (S * 2 ^ d) : Int) + (e - d)) = Q at hq2
  unfold roundMant
  rw [ite_eq_right (show ¬ Q ≤ e - d by omega), ite_eq_right (show ¬ Q ≤ e - d by omega)]
  generalize hK : (Q - (e - d)).toNat = K
  have hK2 : d + 2 ≤ K := by omega
  apply Divdf3.shiftRightRNE_congr (by omega)
  · -- the same quotient by `2^(K-1)`
    have hsplit : 2 ^ (K - 1) = 2 ^ (d + 1) * 2 ^ (K - 1 - (d + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
    congr 1
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hp]
  · -- neither is a multiple of `2^(K-1)`, as neither is one of `2^(d+1)`
    have hdvd : ∀ Z, Z % 2 ^ (K - 1) = 0 → Z % 2 ^ (d + 1) = 0 := by
      intro Z hZ
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega))
        (Nat.dvd_of_mod_eq_zero hZ))
    have hY' : (S * 2 ^ d) % 2 ^ (d + 1) ≠ 0 := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_mod_mul_right, hS, Nat.one_mul]
      omega
    constructor
    · intro h; exact absurd (hdvd _ h) hmod
    · intro h; exact absurd (hdvd _ h) hY'

/-! ## A significand in `[2^61, 2^62)` -/

/-- A normal result (biased exponent `B ∈ [1, 254]`): 38 bits rounded off, the significand
with its implicit bit added to `(B - 1)·2^23` (a carry rolls into the exponent field; from
`B = 254` it reaches `+∞`'s pattern, `255·2^23`). -/
theorem fmaf_rx_normal (s : Bool) {n B : Nat} (h1 : 2 ^ 61 ≤ n) (h2 : n < 2 ^ 62) (hB1 : 1 ≤ B)
    (hB2 : B ≤ 254) :
    Binary32.roundExact s n ((B : Int) - 188) =
      BitVec.ofNat 32 (Binary32.signBit s + ((B - 1) * 2 ^ 23 + shiftRightRNE n 38)) := by
  have hn : n ≠ 0 := by omega
  have hlog : Nat.log2 n = 61 := log2_eq_of_bounds h1 h2
  have lo : 2 ^ 23 ≤ n / 2 ^ 38 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
  have hi : n / 2 ^ 38 < 2 ^ 24 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  have r1 := shiftRightRNE_ge n 38
  have r2 := shiftRightRNE_le n 38
  unfold Binary32.roundExact
  rw [ite_eq_right hn, hlog]
  have hq : Binary32.quantum (((61 : Nat) : Int) + ((B : Int) - 188)) = (B : Int) - 150 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((B : Int) - 150 ≤ (B : Int) - 188) by omega),
    show ((B : Int) - 150 - ((B : Int) - 188)).toNat = 38 by omega]
  generalize shiftRightRNE n 38 = r at r1 r2 ⊢
  unfold Binary32.pack
  by_cases hc : r = 2 ^ 24
  · subst hc
    simp only [↓reduceIte, show ¬ (2 ^ 23 : Nat) < 2 ^ 23 from Nat.lt_irrefl _]
    by_cases ho : (255 : Int) ≤ (B : Int) - 150 + 1 + 150
    · rw [ite_eq_left ho]
      unfold Binary32.infBits
      exact congrArg (BitVec.ofNat 32) (by omega)
    · rw [ite_eq_right ho]
      exact congrArg (BitVec.ofNat 32) (by omega)
  · rw [ite_eq_right hc, ite_eq_right (by omega),
      ite_eq_right (show ¬ ((255 : Int) ≤ (B : Int) - 150 + 150) by omega)]
    exact congrArg (BitVec.ofNat 32) (by omega)

/-- An overflowing result (`B ≥ 255`): `±∞`. -/
theorem fmaf_rx_over (s : Bool) {n B : Nat} (h1 : 2 ^ 61 ≤ n) (h2 : n < 2 ^ 62) (hB : 255 ≤ B) :
    Binary32.roundExact s n ((B : Int) - 188) = Binary32.infBits s := by
  have hn : n ≠ 0 := by omega
  have hlog : Nat.log2 n = 61 := log2_eq_of_bounds h1 h2
  have lo : 2 ^ 23 ≤ n / 2 ^ 38 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
  have hi : n / 2 ^ 38 < 2 ^ 24 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by omega)
  have r1 := shiftRightRNE_ge n 38
  have r2 := shiftRightRNE_le n 38
  unfold Binary32.roundExact
  rw [ite_eq_right hn, hlog]
  have hq : Binary32.quantum (((61 : Nat) : Int) + ((B : Int) - 188)) = (B : Int) - 150 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((B : Int) - 150 ≤ (B : Int) - 188) by omega),
    show ((B : Int) - 150 - ((B : Int) - 188)).toNat = 38 by omega]
  generalize shiftRightRNE n 38 = r at r1 r2 ⊢
  unfold Binary32.pack
  by_cases hc : r = 2 ^ 24
  · subst hc
    simp only [↓reduceIte, show ¬ (2 ^ 23 : Nat) < 2 ^ 23 from Nat.lt_irrefl _]
    rw [ite_eq_left (by omega)]
  · rw [ite_eq_right hc, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- A subnormal result (or zero; the exponent of the last bit `F ≤ -188`, so the leading
bit's is at most `-127`): `-149 - F` bits rounded off (a carry gives `MIN_POSITIVE`'s
pattern). -/
theorem fmaf_rx_sub (s : Bool) {n : Nat} (F : Int) (h1 : 2 ^ 61 ≤ n) (h2 : n < 2 ^ 62)
    (hF : F ≤ -188) :
    Binary32.roundExact s n F =
      BitVec.ofNat 32 (Binary32.signBit s + shiftRightRNE n (-149 - F).toNat) := by
  have hn : n ≠ 0 := by omega
  have hlog : Nat.log2 n = 61 := log2_eq_of_bounds h1 h2
  have hK : 39 ≤ (-149 - F).toNat := by omega
  -- the rounded significand is at most `2^23`
  have hi : n / 2 ^ (-149 - F).toNat < 2 ^ 23 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc n < 2 ^ 62 := h2
      _ = 2 ^ 23 * 2 ^ 39 := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 23 * 2 ^ (-149 - F).toNat := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hK)
  have r2 := shiftRightRNE_le n (-149 - F).toNat
  unfold Binary32.roundExact
  rw [ite_eq_right hn, hlog]
  have hq : Binary32.quantum (((61 : Nat) : Int) + F) = -149 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((-149 : Int) ≤ F) by omega)]
  generalize shiftRightRNE n (-149 - F).toNat = r at r2 ⊢
  rw [ite_eq_right (by omega)]
  unfold Binary32.pack
  by_cases hc : r < 2 ^ 23
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]
    exact congrArg (BitVec.ofNat 32) (by omega)

end Builtins.Float.Fmaf
