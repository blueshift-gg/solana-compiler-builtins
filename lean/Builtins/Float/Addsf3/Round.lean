import Builtins.Float.Round
import Ieee754.Binary32

/-!
# `__addsf3`, layer 2: rounding lemmas for the binary32 model (proved)

The binary32 twins of the `Builtins/Float/Round.lean` lemmas that `__addsf3` needs, about
`Ieee754.Binary32.roundExact` (nothing here mentions bytecode). The rounded significand
is `Binary64.roundMant`, which does not depend on the format.

* `addsf_roundExact_mul_pow`: scaling the exact significand by `2^j` and the exponent by
  `-j` does not change the rounded value.
* `addsf_roundExact_normal`: a significand `N` with leading bit `P ≥ 23` and a normal
  result exponent: the packing `signBit s + (B - 1)·2^23 + r`, `r = shiftRightRNE N (P - 23)`
  (a rounding carry rolls into the exponent field), or `±∞` from exponent field 255.
* `addsf_roundExact_tiny`: an exact result below `2^-126`: `signBit s + N / 2^k`.
* `addsf_roundExact_self`: rounding a normal binary32's own significand and exponent gives
  it back.
* `addsf_srne_lo`, `addsf_srne_hi`: `shiftRightRNE` of `q·2^k + r` is `q` when `r` is below
  half, `q + 1` when above.
-/

namespace Builtins.Float.Addsf3

open Ieee754
open Ieee754.Binary64 (shiftRightRNE roundMant roundMant_mul_pow log2_mul_pow log2_eq_of_bounds
  log2_bounds shiftRightRNE_ge shiftRightRNE_le shiftRightRNE_zero shiftRightRNE_eq_add)

/-- `Binary32.roundExact`, through `roundMant`. -/
theorem addsf_roundExact_eq_roundMant (s : Bool) (m : Nat) (e : Int) :
    Binary32.roundExact s m e =
      if m = 0 then Binary32.zeroBits s
      else if roundMant m e (Binary32.quantum ((Nat.log2 m : Int) + e)) = 2 ^ 24 then
        Binary32.pack s (2 ^ 23) (Binary32.quantum ((Nat.log2 m : Int) + e) + 1)
      else Binary32.pack s (roundMant m e (Binary32.quantum ((Nat.log2 m : Int) + e)))
        (Binary32.quantum ((Nat.log2 m : Int) + e)) := rfl

/-- Scaling the exact significand by `2^j` and the exponent by `-j` does not change the
rounded value. -/
theorem addsf_roundExact_mul_pow (s : Bool) (m : Nat) (e : Int) (j : Nat) :
    Binary32.roundExact s (m * 2 ^ j) (e - j) = Binary32.roundExact s m e := by
  by_cases hm : m = 0
  · subst hm; simp [Binary32.roundExact]
  have hm' : m * 2 ^ j ≠ 0 := Nat.mul_ne_zero hm (by have := Nat.two_pow_pos j; omega)
  rw [addsf_roundExact_eq_roundMant, addsf_roundExact_eq_roundMant, ite_eq_right hm',
    ite_eq_right hm, log2_mul_pow hm]
  have hq : (((Nat.log2 m + j : Nat) : Int) + (e - j)) = (Nat.log2 m : Int) + e := by
    push_cast; omega
  rw [hq, roundMant_mul_pow]

/-- The rounded significand of a normalized `N` (leading bit `P ≥ 23`) lies in
`[2^23, 2^24]`. -/
theorem addsf_srne_bounds {N P : Nat} (hP : 23 ≤ P) (h1 : 2 ^ P ≤ N) (h2 : N < 2 ^ (P + 1)) :
    2 ^ 23 ≤ shiftRightRNE N (P - 23) ∧ shiftRightRNE N (P - 23) ≤ 2 ^ 24 := by
  have hp : 2 ^ P = 2 ^ 23 * 2 ^ (P - 23) := by rw [← Nat.pow_add]; congr 1; omega
  have hp1 : 2 ^ (P + 1) = 2 ^ 24 * 2 ^ (P - 23) := by rw [← Nat.pow_add]; congr 1; omega
  have hd := Nat.two_pow_pos (P - 23)
  have lo : 2 ^ 23 ≤ N / 2 ^ (P - 23) := (Nat.le_div_iff_mul_le hd).2 (hp ▸ h1)
  have hi : N / 2 ^ (P - 23) < 2 ^ 24 := (Nat.div_lt_iff_lt_mul hd).2 (hp1 ▸ h2)
  have := shiftRightRNE_ge N (P - 23)
  have := shiftRightRNE_le N (P - 23)
  omega

/-- Rounding a normalized significand into a normal binade. `N` has its leading bit at
`P ≥ 23`, and the result exponent `e + P` is at least `-126` (`1 ≤ e + P + 127`, the
biased exponent `B`). Then the result is `(B - 1)·2^23 + r` with
`r = shiftRightRNE N (P - 23) ∈ [2^23, 2^24]`, under the sign bit; or `±∞` when that sum
reaches the exponent field `255`. -/
theorem addsf_roundExact_normal (s : Bool) {N P : Nat} (e : Int) (hP : 23 ≤ P) (h1 : 2 ^ P ≤ N)
    (h2 : N < 2 ^ (P + 1)) (hB : 1 ≤ e + P + 127) :
    Binary32.roundExact s N e =
      if 255 * 2 ^ 23 ≤ (e + P + 126).toNat * 2 ^ 23 + shiftRightRNE N (P - 23) then
        Binary32.infBits s
      else BitVec.ofNat 32 (Binary32.signBit s + ((e + P + 126).toNat * 2 ^ 23 +
        shiftRightRNE N (P - 23))) := by
  have hN : N ≠ 0 := by have := Nat.two_pow_pos P; omega
  have hlog := log2_eq_of_bounds h1 h2
  have hq : Binary32.quantum ((Nat.log2 N : Int) + e) = P + e - 23 := by
    rw [hlog]; unfold Binary32.quantum; omega
  have hm : roundMant N e (P + e - 23) = shiftRightRNE N (P - 23) := by
    unfold roundMant
    by_cases hP' : P = 23
    · subst hP'
      rw [ite_eq_left (show ((23 : Nat) : Int) + e - 23 ≤ e by omega),
        show (e - ((23 : Nat) + e - 23)).toNat = 0 by omega, Nat.sub_self, shiftRightRNE_zero]
      simp
    · rw [ite_eq_right (by omega)]; congr 1; omega
  obtain ⟨lo, hi⟩ := addsf_srne_bounds hP h1 h2
  rw [addsf_roundExact_eq_roundMant, ite_eq_right hN, hq, hm]
  generalize shiftRightRNE N (P - 23) = r at lo hi ⊢
  generalize hBn : (e + P + 126).toNat = Bn
  have hBn' : (Bn : Int) = e + P + 126 := by omega
  simp only [Nat.reducePow] at lo hi ⊢
  unfold Binary32.pack
  by_cases hc : r = 16777216
  · subst hc
    simp only [Nat.reducePow, ↓reduceIte, Nat.lt_irrefl]
    by_cases ho : (255 : Int) ≤ P + e - 23 + 1 + 150
    · have h' : 255 * 8388608 ≤ Bn * 8388608 + 16777216 := by omega
      simp only [ho, h', ↓reduceIte]
    · have h' : ¬ 255 * 8388608 ≤ Bn * 8388608 + 16777216 := by omega
      simp only [ho, h', ↓reduceIte]
      exact congrArg (BitVec.ofNat 32) (by omega)
  · have hl : ¬ r < 8388608 := by omega
    simp only [hc, hl, Nat.reducePow, ↓reduceIte]
    by_cases ho : (255 : Int) ≤ P + e - 23 + 150
    · have h' : 255 * 8388608 ≤ Bn * 8388608 + r := by omega
      simp only [ho, h', ↓reduceIte]
    · have h' : ¬ 255 * 8388608 ≤ Bn * 8388608 + r := by omega
      simp only [ho, h', ↓reduceIte]
      exact congrArg (BitVec.ofNat 32) (by omega)

/-- An exact result below `2^-126`: the significand `N > 0` at exponent `e ≤ -149` is a
multiple of `2^k` (`k = -149 - e`) and `N / 2^k < 2^23`: the subnormal (or zero-exponent)
pattern `N / 2^k`, under the sign bit. -/
theorem addsf_roundExact_tiny (s : Bool) {N : Nat} {e : Int} {k : Nat} (hk : (k : Int) = -149 - e)
    (h0 : N ≠ 0) (hd : N % 2 ^ k = 0) (hlt : N / 2 ^ k < 2 ^ 23) :
    Binary32.roundExact s N e = BitVec.ofNat 32 (Binary32.signBit s + N / 2 ^ k) := by
  have hpk := Nat.two_pow_pos k
  have hNk : N = N / 2 ^ k * 2 ^ k := (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)).symm
  have hlog : Nat.log2 N < 23 + k := by
    rw [Nat.log2_lt h0]
    calc N = N / 2 ^ k * 2 ^ k := hNk
      _ < 2 ^ 23 * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt hpk
      _ = 2 ^ (23 + k) := by rw [Nat.pow_add]
  have hq : Binary32.quantum ((Nat.log2 N : Int) + e) = -149 := by
    unfold Binary32.quantum; omega
  have hm : roundMant N e (-149) = N / 2 ^ k := by
    unfold roundMant
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left (by omega), show (e - -149).toNat = 0 by omega]; simp
    · rw [ite_eq_right (by omega), show (-149 - e).toNat = k by omega]
      conv => lhs; rw [hNk]
      exact Binary64.shiftRightRNE_mul_pow_self _ _
  rw [addsf_roundExact_eq_roundMant, ite_eq_right h0, hq, hm,
    ite_eq_right (by simp only [Nat.reducePow] at hlt ⊢; omega)]
  unfold Binary32.pack
  rw [ite_eq_left hlt]

/-- Rounding the significand `m ∈ [2^23, 2^24)` of a normal binary32 at its own exponent
`E - 150` (`1 ≤ E ≤ 254`) gives its pattern back: `signBit s + E·2^23 + (m - 2^23)`. -/
theorem addsf_roundExact_self (s : Bool) {m E : Nat} (h1 : 2 ^ 23 ≤ m) (h2 : m < 2 ^ 24)
    (hE1 : 1 ≤ E) (hE2 : E ≤ 254) :
    Binary32.roundExact s m ((E : Int) - 150) =
      BitVec.ofNat 32 (Binary32.signBit s + (E * 2 ^ 23 + (m - 2 ^ 23))) := by
  rw [addsf_roundExact_normal s (P := 23) _ (by decide) h1 h2 (by omega), Nat.sub_self,
    shiftRightRNE_zero, show ((E : Int) - 150 + ((23 : Nat) : Int) + 126).toNat = E - 1 by omega]
  rw [ite_eq_right (by simp only [Nat.reducePow] at *; omega)]
  apply congrArg (BitVec.ofNat 32)
  have : (E - 1) * 2 ^ 23 + m = E * 2 ^ 23 + (m - 2 ^ 23) := by
    rw [Nat.sub_mul, Nat.one_mul]; have : 2 ^ 23 ≤ E * 2 ^ 23 := Nat.le_mul_of_pos_left _ hE1
    omega
  omega

theorem addsf_divmod {q r k : Nat} (hrk : r < 2 ^ k) :
    (q * 2 ^ k + r) / 2 ^ k = q ∧ (q * 2 ^ k + r) % 2 ^ k = r := by
  rw [show q * 2 ^ k + r = r + q * 2 ^ k by omega, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
    Nat.div_eq_of_lt hrk, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrk]
  exact ⟨rfl, rfl⟩

/-- `shiftRightRNE (q·2^k + r) k = q` for `r` below half. -/
theorem addsf_srne_lo {q r k : Nat} (hk : 0 < k) (hr : r < 2 ^ (k - 1)) :
    shiftRightRNE (q * 2 ^ k + r) k = q := by
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  obtain ⟨hd, hm⟩ := addsf_divmod (q := q) (show r < 2 ^ k by omega)
  rw [shiftRightRNE_eq_add _ hk, hd, hm, ite_eq_right (by omega), Nat.add_zero]

/-- `shiftRightRNE (q·2^k + r) k = q + 1` for `r` above half. -/
theorem addsf_srne_hi {q r k : Nat} (hk : 0 < k) (hr1 : 2 ^ (k - 1) < r) (hr2 : r < 2 ^ k) :
    shiftRightRNE (q * 2 ^ k + r) k = q + 1 := by
  obtain ⟨hd, hm⟩ := addsf_divmod (q := q) hr2
  rw [shiftRightRNE_eq_add _ hk, hd, hm, ite_eq_left (by omega)]

end Builtins.Float.Addsf3
