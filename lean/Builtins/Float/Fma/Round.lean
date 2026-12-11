import Ieee754.Binary64
import Builtins.Float.Round
import Builtins.Float.Divdf3.RoundExtra
import Builtins.Float.Fmaf.Round

/-!
# `fma`, layer 2: rounding lemmas for the binary64 model

Facts about `Ieee754.Binary64.roundExact` that the `fma` proof needs, over `Nat`, with no
reference to bytecode (the binary64 twins of `Builtins/Float/Fmaf/Round.lean`):

* `fma_rx_sandwich`: a value strictly between `(S - 1)·2^d` and `(S + 1)·2^d`, `S` odd,
  rounds as `S·2^d` does, once the rounding point lies two places above `2^d`
  (`2^54 ≤ S`, or the exponent of `S`'s last bit at most `-1076`, below every binary64
  ulp). This is why `fma`'s sticky bit (the shifted-out bits ORed into the last bit) is
  exact: the shifted operand's sum is such an `S`.
* `fma_rx_normal`, `fma_rx_over`, `fma_rx_sub`: `roundExact` of a significand
  `n ∈ [2^61, 2^62)` by the binade of the result, as the bytecode rounds it: 9 bits off and
  the biased exponent minus one `E` added for a normal result (a carry rolling into the
  exponent field, up to `+∞`), `±∞` from `E = 2046`, `-1074 - F` bits off for a subnormal
  one (`F` the exponent of the last bit).
-/

namespace Builtins.Float.Fma

open Ieee754
open Ieee754.Binary64 (shiftRightRNE roundMant log2_eq_of_bounds log2_bounds log2_mul_pow
  roundMant_mul_pow shiftRightRNE_ge shiftRightRNE_le roundExact_mul_pow roundExact_eq_roundMant)

/-- Two nonzero significands at one exponent with the same quantum and the same rounded
significand round alike. -/
theorem fma_rx_congr (s : Bool) {X Y : Nat} (e : Int) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hq : Binary64.quantum ((Nat.log2 X : Int) + e) = Binary64.quantum ((Nat.log2 Y : Int) + e))
    (hm : roundMant X e (Binary64.quantum ((Nat.log2 X : Int) + e)) =
      roundMant Y e (Binary64.quantum ((Nat.log2 Y : Int) + e))) :
    Binary64.roundExact s X e = Binary64.roundExact s Y e := by
  rw [roundExact_eq_roundMant, roundExact_eq_roundMant, ite_eq_right hX, ite_eq_right hY, hm, hq]

/-- A value strictly between `(S - 1)·2^d` and `(S + 1)·2^d`, `S` odd, rounds as `S`
(at the exponent `e` of `S`'s last bit) when the rounding point is at least two places
above `2^d`: `2^54 ≤ S` (every binary64 significand has 53 bits), or `e ≤ -1076`. -/
theorem fma_rx_sandwich (s : Bool) {X S d : Nat} (e : Int) (hS : S % 2 = 1)
    (hlo : (S - 1) * 2 ^ d < X) (hhi : X < (S + 1) * 2 ^ d) (hsafe : 2 ^ 54 ≤ S ∨ e ≤ -1076) :
    Binary64.roundExact s X (e - d) = Binary64.roundExact s S e := by
  rw [← roundExact_mul_pow s S e d]
  have hp := Nat.two_pow_pos d
  have hX : X ≠ 0 := by omega
  have hS0 : S ≠ 0 := by omega
  have hY : S * 2 ^ d ≠ 0 := Nat.mul_ne_zero hS0 (by omega)
  obtain ⟨hdiv, hmod⟩ := Fmaf.fmaf_div_sandwich hS hlo hhi
  have hlogY : Nat.log2 (S * 2 ^ d) = Nat.log2 S + d := log2_mul_pow hS0 d
  obtain ⟨hL1, hL2⟩ := log2_bounds hS0
  -- the quantum, the same for both, at least `e + 2`
  have hq : Binary64.quantum ((Nat.log2 X : Int) + (e - d)) =
      Binary64.quantum ((Nat.log2 (S * 2 ^ d) : Int) + (e - d)) ∧
      e + 2 ≤ Binary64.quantum ((Nat.log2 (S * 2 ^ d) : Int) + (e - d)) := by
    rw [hlogY]
    by_cases h1 : S = 1
    · subst h1
      have he : e ≤ -1076 := by
        rcases hsafe with h | h
        · exact absurd h (by decide)
        · exact h
      have hXd : X < 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      have hlx : Nat.log2 X < d + 1 := (Nat.log2_lt hX).2 hXd
      have h1 : Nat.log2 1 = 0 := by decide
      unfold Binary64.quantum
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
      unfold Binary64.quantum
      rcases hsafe with h | h
      · have : 54 ≤ Nat.log2 S := (Nat.le_log2 hS0).2 h
        omega
      · omega
  obtain ⟨hqe, hq2⟩ := hq
  apply fma_rx_congr s (e - d) hX hY hqe
  rw [hqe]
  generalize Binary64.quantum ((Nat.log2 (S * 2 ^ d) : Int) + (e - d)) = Q at hq2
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

/-- A normal result (the biased exponent minus one `E ∈ [0, 2045]`): 9 bits rounded off,
the significand with its implicit bit added to `E·2^52` (a carry rolls into the exponent
field; from `E = 2045` it reaches `+∞`'s pattern, `2047·2^52`). -/
theorem fma_rx_normal (s : Bool) {n E : Nat} (h1 : 2 ^ 61 ≤ n) (h2 : n < 2 ^ 62) (hE : E ≤ 2045) :
    Binary64.roundExact s n ((E : Int) - 1083) =
      BitVec.ofNat 64 (Binary64.signBit s + (E * 2 ^ 52 + shiftRightRNE n 9)) := by
  have hN := Binary64.roundExact_normal s (N := n) (P := 61) ((E : Int) - 1083) (by decide)
    h1 h2 (by omega)
  rw [hN, show ((E : Int) - 1083 + ((61 : Nat) : Int) + 1022).toNat = E by omega]
  obtain ⟨lo, hi⟩ := Binary64.shiftRightRNE_normal_bounds (N := n) (P := 61) (by decide) h1 h2
  simp only [show (61 - 52 : Nat) = 9 from rfl] at lo hi ⊢
  split
  · rename_i h
    have : E * 2 ^ 52 + shiftRightRNE n 9 = 2047 * 2 ^ 52 := by omega
    rw [this]; rfl
  · rfl

/-- An overflowing result (`E ≥ 2046`): `±∞`. -/
theorem fma_rx_over (s : Bool) {n E : Nat} (h1 : 2 ^ 61 ≤ n) (h2 : n < 2 ^ 62) (hE : 2046 ≤ E) :
    Binary64.roundExact s n ((E : Int) - 1083) = Binary64.infBits s := by
  have hN := Binary64.roundExact_normal s (N := n) (P := 61) ((E : Int) - 1083) (by decide)
    h1 h2 (by omega)
  rw [hN, show ((E : Int) - 1083 + ((61 : Nat) : Int) + 1022).toNat = E by omega]
  obtain ⟨lo, hi⟩ := Binary64.shiftRightRNE_normal_bounds (N := n) (P := 61) (by decide) h1 h2
  simp only [show (61 - 52 : Nat) = 9 from rfl] at lo hi ⊢
  rw [ite_eq_left (by omega)]

/-- A subnormal result (or zero; the exponent of the last bit `F ≤ -1084`, so the leading
bit's is at most `-1023`): `-1074 - F` bits rounded off (a carry gives `MIN_POSITIVE`'s
pattern). -/
theorem fma_rx_sub (s : Bool) {n : Nat} (F : Int) (h1 : 2 ^ 61 ≤ n) (h2 : n < 2 ^ 62)
    (hF : F ≤ -1084) :
    Binary64.roundExact s n F =
      BitVec.ofNat 64 (Binary64.signBit s + shiftRightRNE n (-1074 - F).toNat) := by
  have hn : n ≠ 0 := by omega
  have hlog : Nat.log2 n = 61 := log2_eq_of_bounds h1 h2
  have hK : 10 ≤ (-1074 - F).toNat := by omega
  -- the rounded significand is at most `2^52`
  have hi : n / 2 ^ (-1074 - F).toNat < 2 ^ 52 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc n < 2 ^ 62 := h2
      _ = 2 ^ 52 * 2 ^ 10 := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 52 * 2 ^ (-1074 - F).toNat :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hK)
  have r2 := shiftRightRNE_le n (-1074 - F).toNat
  unfold Binary64.roundExact
  rw [ite_eq_right hn, hlog]
  have hq : Binary64.quantum (((61 : Nat) : Int) + F) = -1074 := by
    unfold Binary64.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((-1074 : Int) ≤ F) by omega)]
  generalize shiftRightRNE n (-1074 - F).toNat = r at r2 ⊢
  rw [ite_eq_right (by omega)]
  unfold Binary64.pack
  by_cases hc : r < 2 ^ 52
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc, ite_eq_right (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)

end Builtins.Float.Fma
