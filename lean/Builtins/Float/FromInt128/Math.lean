import Builtins.Float.FromInt128.Impl
import Builtins.Float.Round
import Builtins.Float.FloatundidfMath
import Builtins.Float.F32Conv

/-!
# The 128-bit integer to float conversions: the transcription is the model

`fti64_val` and `fti32_val` prove that `ftiImpl` (`FromInt128/Impl.lean`) with binary64's
and binary32's constants is the model's rounding of `hi · 2^64 + lo` (`roundExact`, under
any sign: the bits plus the sign bit), and that its bits stay below the sign bit:

* `ftiSearch_eq`: the search ends with `n = 63 - log2 h` (`fti_step`, one step at a time,
  the step by 16 ORing a count of 0 or 32).
* `ftiWin_val`: for `hi ≠ 0` the window is the value's bits from `j = log2 hi + 1` up,
  normalized to bit 63, with bit 0 set if any bit below `j` is; `fti_sRNE_sticky`:
  rounding off `k ≥ 2` bits of such a window is rounding off `k + j` bits of the value.
* `ftiTail_toNat`: the tail adds the exponent field to the significand rounded to nearest
  even (`adj_toNat`, `Float/FloatundidfMath.lean`).
* The model's side: `roundExact_normal` (binary64; the `hi = 0` path after
  `roundExact_mul_pow`), `roundExact32_int` (binary32 below `2^64`, `Float/F32Conv.lean`)
  and `fti_roundExact32` (binary32 up to `2^128`, where a carry reaches the infinity).

For the signed conversions, `fti_abs` (the halves `ftiAbsHi`, `ftiAbsLo` hold `|i|`),
`fti_neg` and `fti_and_pow` (the sign bit of `hi`).
-/

namespace Builtins.Float

open Ieee754.Binary64 (shiftRightRNE shiftRightRNE_eq_round_sticky log2_bounds
  log2_eq_of_bounds log2_mul_pow shiftRightRNE_le roundExact_normal roundExact_mul_pow)

/-! ## The sticky window -/

/-- Rounding off `k ≥ 2` bits of a window `W` of `V` (its bits from `j` up, its bit 0 set
if a bit of `V` below `j` is: `W / 2 = V / 2^(j+1)`, `W` even iff `V`'s bits below
`j + 1` are zero) is rounding off `k + j` bits of `V`. -/
theorem fti_sRNE_sticky (V W k j : Nat) (hk : 2 ≤ k) (h1 : W / 2 = V / 2 ^ (j + 1))
    (h2 : W % 2 = 0 ↔ V % 2 ^ (j + 1) = 0) :
    shiftRightRNE W k = shiftRightRNE V (k + j) := by
  rw [shiftRightRNE_eq_round_sticky W (by omega), shiftRightRNE_eq_round_sticky V (by omega)]
  -- `W = 2 Q + b`, `Q = V / 2^(j+1)`
  have hW : W = 2 * (V / 2 ^ (j + 1)) + W % 2 := by omega
  generalize hQ : V / 2 ^ (j + 1) = Q at hW
  have hpk : ∀ a : Nat, 2 ^ (a + 1) = 2 * 2 ^ a := fun a => by rw [Nat.pow_succ]; omega
  -- the truncations
  have hq1 : W / 2 ^ k = Q / 2 ^ (k - 1) := by
    rw [show k = (k - 1) + 1 by omega, hpk, ← Nat.div_div_eq_div_mul, Nat.add_sub_cancel]
    congr 1; omega
  have hq2 : V / 2 ^ (k + j) = Q / 2 ^ (k - 1) := by
    rw [← hQ, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  -- the round bits
  have hr1 : W / 2 ^ (k - 1) = Q / 2 ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, hpk, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  have hr2 : V / 2 ^ (k + j - 1) = Q / 2 ^ (k - 2) := by
    rw [← hQ, Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2; omega
  -- the sticky bits
  have hs1 : W % 2 ^ (k - 1) = 0 ↔ Q % 2 ^ (k - 2) = 0 ∧ W % 2 = 0 := by
    have e : W % 2 ^ (k - 1) = W % 2 + 2 * (W / 2 % 2 ^ (k - 2)) := by
      rw [show k - 1 = 1 + (k - 2) by omega, Nat.pow_add, Nat.pow_one, Nat.mod_mul]
    have e2 : W / 2 = Q := by omega
    rw [e, e2]; omega
  have hs2 : V % 2 ^ (k + j - 1) = 0 ↔ Q % 2 ^ (k - 2) = 0 ∧ V % 2 ^ (j + 1) = 0 := by
    have e : V % 2 ^ (k + j - 1) = V % 2 ^ (j + 1) + 2 ^ (j + 1) * (V / 2 ^ (j + 1) % 2 ^ (k - 2)) := by
      rw [show k + j - 1 = (j + 1) + (k - 2) by omega, Nat.pow_add, Nat.mod_mul]
    rw [e, hQ]
    have := Nat.two_pow_pos (j + 1)
    constructor
    · intro h
      have h' : 2 ^ (j + 1) * (Q % 2 ^ (k - 2)) = 0 := by omega
      rcases Nat.mul_eq_zero.1 h' with h'' | h''
      · omega
      · omega
    · rintro ⟨a, b⟩; rw [a, b]; simp
  rw [hq1, hq2, hr1, hr2]
  congr 1
  by_cases hc : Q / 2 ^ (k - 2) % 2 = 1
  · simp only [hc, true_and]
    have e : (W % 2 ^ (k - 1) ≠ 0) ↔ (V % 2 ^ (k + j - 1) ≠ 0) := by
      constructor
      · intro h h0; exact h (hs1.2 ⟨(hs2.1 h0).1, h2.2 (hs2.1 h0).2⟩)
      · intro h h0; exact h (hs2.2 ⟨(hs1.1 h0).1, h2.1 (hs1.1 h0).2⟩)
    simp only [e]
  · simp only [hc, false_and]

/-! ## The leading-zero search -/

theorem fti_add_ofNat (n : BitVec 64) (a b : Nat) :
    n + BitVec.ofNat 64 a + BitVec.ofNat 64 b = n + BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ftiS1_eq (C : BitVec 64 → BitVec 64) (w n : BitVec 64) (h1 : 2 ^ 30 ≤ w.toNat)
    (h2 : w.toNat < 2 ^ 32) :
    ftiS1 C w n = C (n + BitVec.ofNat 64 (31 - Nat.log2 w.toNat)) := by
  have hw : w.toNat ≠ 0 := by omega
  unfold ftiS1
  by_cases hc : 0x7fffffff#64 < w
  · have hc' : 0x7fffffff < w.toNat := hc
    rw [ite_eq_left hc, log2_eq_of_bounds (L := 31) (by omega) (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  · have hc' : ¬ 0x7fffffff < w.toNat := hc
    rw [ite_eq_right hc, log2_eq_of_bounds (L := 30) (by omega) (by omega)]

/-- One step of the search: below `2^t` (`t + k = 32`), shift by `k` and count `k`. -/
theorem fti_step {X : BitVec 64} {S' : BitVec 64 → BitVec 64 → BitVec 64}
    {C : BitVec 64 → BitVec 64} (k t : Nat) (htk : t + k = 32) (hkt : k ≤ t)
    (hS' : ∀ w n, 2 ^ t ≤ w.toNat → w.toNat < 2 ^ 32 →
      S' w n = C (n + BitVec.ofNat 64 (31 - Nat.log2 w.toNat)))
    (w n : BitVec 64) (h1 : 2 ^ (t - k) ≤ w.toNat) (h2 : w.toNat < 2 ^ 32)
    (hdef : X = if BitVec.ofNat 64 (2 ^ t - 1) < w then S' w n
      else S' (w <<< k) (n + BitVec.ofNat 64 k)) :
    X = C (n + BitVec.ofNat 64 (31 - Nat.log2 w.toNat)) := by
  have ht : 2 ^ t - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpt := Nat.two_pow_pos t
  have hc' : BitVec.ofNat 64 (2 ^ t - 1) < w ↔ 2 ^ t - 1 < w.toNat := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  have hw : w.toNat ≠ 0 := by have := Nat.two_pow_pos (t - k); omega
  rw [hdef]
  by_cases hc : BitVec.ofNat 64 (2 ^ t - 1) < w
  · rw [ite_eq_left hc]; exact hS' w n (by have := hc'.1 hc; omega) h2
  · rw [ite_eq_right hc]
    have hlt : w.toNat < 2 ^ t := by have := mt hc'.2 hc; omega
    have hkt2 : 2 ^ t * 2 ^ k = 2 ^ 32 := by rw [← Nat.pow_add, htk]
    have hlo : 2 ^ (t - k) * 2 ^ k = 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    have hsh : (w <<< k).toNat = w.toNat * 2 ^ k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      calc w.toNat * 2 ^ k < 2 ^ t * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
        _ = 2 ^ 32 := hkt2
        _ < 2 ^ 64 := by decide
    have hL : Nat.log2 w.toNat < t := (Nat.log2_lt hw).2 hlt
    rw [hS' _ _ (by rw [hsh, ← hlo]; exact Nat.mul_le_mul_right _ h1)
      (by rw [hsh, ← hkt2]; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)),
      hsh, log2_mul_pow hw, fti_add_ofNat,
      show k + (31 - (Nat.log2 w.toNat + k)) = 31 - Nat.log2 w.toNat by omega]

theorem ftiS2_eq (C : BitVec 64 → BitVec 64) (w n : BitVec 64) (h1 : 2 ^ 28 ≤ w.toNat)
    (h2 : w.toNat < 2 ^ 32) :
    ftiS2 C w n = C (n + BitVec.ofNat 64 (31 - Nat.log2 w.toNat)) :=
  fti_step 2 30 rfl (by decide) (fun w n h1 h2 => ftiS1_eq C w n h1 h2) w n h1 h2 rfl

theorem ftiS4_eq (C : BitVec 64 → BitVec 64) (w n : BitVec 64) (h1 : 2 ^ 24 ≤ w.toNat)
    (h2 : w.toNat < 2 ^ 32) :
    ftiS4 C w n = C (n + BitVec.ofNat 64 (31 - Nat.log2 w.toNat)) :=
  fti_step 4 28 rfl (by decide) (fun w n h1 h2 => ftiS2_eq C w n h1 h2) w n h1 h2 rfl

theorem ftiS8_eq (C : BitVec 64 → BitVec 64) (w n : BitVec 64) (h1 : 2 ^ 16 ≤ w.toNat)
    (h2 : w.toNat < 2 ^ 32) :
    ftiS8 C w n = C (n + BitVec.ofNat 64 (31 - Nat.log2 w.toNat)) :=
  fti_step 8 24 rfl (by decide) (fun w n h1 h2 => ftiS4_eq C w n h1 h2) w n h1 h2 rfl

/-- The step by 16 ORs the count in: the same as adding it, for a count of `0` or `32`. -/
theorem ftiS16_eq (C : BitVec 64 → BitVec 64) (w n : BitVec 64) (hn : n = 0#64 ∨ n = 32#64)
    (h1 : 1 ≤ w.toNat) (h2 : w.toNat < 2 ^ 32) :
    ftiS16 C w n = C (n + BitVec.ofNat 64 (31 - Nat.log2 w.toNat)) := by
  have hor : n ||| 16#64 = n + BitVec.ofNat 64 16 := by rcases hn with rfl | rfl <;> decide
  exact fti_step 16 16 rfl (by decide) (fun w n h1 h2 => ftiS8_eq C w n h1 h2) w n h1 h2
    (by rw [ftiS16, hor])

/-- The search finds the leading zeros: `C (63 - log2 h)`. -/
theorem ftiSearch_eq (C : BitVec 64 → BitVec 64) (h : BitVec 64) (hh : h.toNat ≠ 0) :
    ftiSearch C h = C (BitVec.ofNat 64 (63 - Nat.log2 h.toNat)) := by
  have hx := h.isLt
  obtain ⟨hlo, hhi⟩ := log2_bounds hh
  have hsh : (h >>> 32).toNat = h.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold ftiSearch
  by_cases hc : h >>> 32 = 0#64
  · have hlt : h.toNat < 2 ^ 32 := by
      have := congrArg BitVec.toNat hc; rw [hsh] at this; simp at this; omega
    have hL : Nat.log2 h.toNat < 32 := (Nat.log2_lt hh).2 hlt
    rw [ite_eq_left hc, ftiS16_eq C h _ (Or.inr rfl) (by omega) hlt]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have hge : 2 ^ 32 ≤ h.toNat := by
      have : (h >>> 32).toNat ≠ 0 := fun e => hc (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      rw [hsh] at this; omega
    have hL : 32 ≤ Nat.log2 h.toNat := (Nat.le_log2 hh).2 hge
    have hL64 : Nat.log2 h.toNat < 64 := (Nat.log2_lt hh).2 hx
    have hlog : Nat.log2 (h.toNat / 2 ^ 32) = Nat.log2 h.toNat - 32 := by
      apply log2_eq_of_bounds
      · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2
          (by rw [← Nat.pow_add, show Nat.log2 h.toNat - 32 + 32 = Nat.log2 h.toNat by omega]; exact hlo)
      · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
          (by rw [← Nat.pow_add, show Nat.log2 h.toNat - 32 + 1 + 32 = Nat.log2 h.toNat + 1 by omega]; exact hhi)
    rw [ite_eq_right hc, ftiS16_eq C _ _ (Or.inl rfl) (by rw [hsh]; omega)
      (by rw [hsh]; omega), hsh, hlog]
    congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-! ## The tail -/

/-- The tail rounds off the `63 - P` low bits of a normalized `top` (to nearest, ties to
even) and adds the exponent field `(e - n) · 2^P`; a carry of the significand rolls into
it. -/
theorem ftiTail_toNat (P : Nat) (hP : P = 52 ∨ P = 23) (top n e : BitVec 64)
    (ht : 2 ^ 63 ≤ top.toNat) (he : (e - n).toNat * 2 ^ P + 2 ^ (P + 1) < 2 ^ 64) :
    (ftiTail P top n e).toNat = (e - n).toNat * 2 ^ P + shiftRightRNE top.toNat (63 - P) := by
  have htl := top.isLt
  generalize hE : (e - n) = E at he
  unfold ftiTail
  rw [hE]
  have hq : (top >>> (63 - P)).toNat = top.toNat / 2 ^ (63 - P) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hd : (top <<< (P + 1)).toNat = top.toNat % 2 ^ (63 - P) * 2 ^ (P + 1) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show 2 ^ 64 = 2 ^ (63 - P) * 2 ^ (P + 1) by rcases hP with rfl | rfl <;> rfl,
      Nat.mul_mod_mul_right]
  have hE' : (E <<< P).toNat = E.toNat * 2 ^ P := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (P + 1); omega)]
  have hr := Ieee754.Binary64.shiftRightRNE_le top.toNat (63 - P)
  rw [Ieee754.Binary64.shiftRightRNE_eq_add top.toNat (by rcases hP with rfl | rfl <;> decide)] at hr ⊢
  rw [BitVec.toNat_add, BitVec.toNat_add, adj_toNat, hq, hd, hE']
  rcases hP with rfl | rfl
  · simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at ht htl he hr ⊢
    split <;> split <;> omega
  · simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd] at ht htl he hr ⊢
    split <;> split <;> omega

/-! ## The window -/

theorem fti_xor63 : ∀ k < 64, k ^^^ 63 = 63 - k := by decide

theorem fti_or_one (W : Nat) : W ||| 1 = 2 * (W / 2) + 1 := by
  have h1 : (W ||| 1) / 2 = W / 2 := by rw [Nat.or_div_two]; simp
  have h2 : (W ||| 1) % 2 = 1 := Nat.or_mod_two_eq_one.2 (Or.inr rfl)
  omega

/-- The window of the `hi ≠ 0` path at the shift `63 - log2 hi`: the value
`V = hi · 2^64 + lo` from bit `L + 1` up (`L = log2 hi`), normalized to bit 63, with the
sticky bit 0 (as `fti_sRNE_sticky` takes it, for `j = L + 1`). -/
theorem ftiWin_val (lo hi : BitVec 64) (hh : hi.toNat ≠ 0) :
    2 ^ 63 ≤ (ftiWin lo hi (BitVec.ofNat 64 (63 - Nat.log2 hi.toNat))).toNat ∧
    (ftiWin lo hi (BitVec.ofNat 64 (63 - Nat.log2 hi.toNat))).toNat / 2 =
      (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (Nat.log2 hi.toNat + 1 + 1) ∧
    ((ftiWin lo hi (BitVec.ofNat 64 (63 - Nat.log2 hi.toNat))).toNat % 2 = 0 ↔
      (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ (Nat.log2 hi.toNat + 1 + 1) = 0) := by
  have hx := hi.isLt
  have hlx := lo.isLt
  obtain ⟨hL1, hL2⟩ := log2_bounds hh
  have hL : Nat.log2 hi.toNat < 64 := (Nat.log2_lt hh).2 hx
  generalize hLd : Nat.log2 hi.toNat = L at hL1 hL2 hL
  have hk : (BitVec.ofNat 64 (63 - L)).toNat = 63 - L := by
    rw [BitVec.toNat_ofNat]; omega
  have hpow : 2 ^ (L + 1) * 2 ^ (63 - L) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  -- the three parts
  have hA : (lo >>> 1 >>> (((BitVec.ofNat 64 (63 - L)) ^^^ 63#64).toNat % 64)).toNat =
      lo.toNat / 2 ^ (L + 1) := by
    rw [BitVec.toNat_xor, hk, show (63#64).toNat = 63 from rfl, fti_xor63 _ (by omega),
      BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    congr 2; omega
  have hB : (hi <<< ((BitVec.ofNat 64 (63 - L)).toNat % 64)).toNat = hi.toNat * 2 ^ (63 - L) := by
    rw [hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : 63 - L < 64),
      Nat.mod_eq_of_lt]
    rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos _)
  have hS : (lo <<< ((BitVec.ofNat 64 (63 - L)).toNat % 64) = 0#64) ↔ lo.toNat % 2 ^ (L + 1) = 0 := by
    rw [hk, Nat.mod_eq_of_lt (by omega : 63 - L < 64)]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hpow, Nat.mul_mod_mul_right] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      rcases Nat.mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' (Nat.ne_of_gt (Nat.two_pow_pos _))
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← hpow, Nat.mul_mod_mul_right, h]; simp
  -- the window without its sticky bit: `V / 2^(L+1)`
  have hlt : lo.toNat / 2 ^ (L + 1) < 2 ^ (63 - L) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [Nat.mul_comm, hpow]; exact hlx
  have hV : hi.toNat * 2 ^ 64 + lo.toNat = lo.toNat + (hi.toNat * 2 ^ (63 - L)) * 2 ^ (L + 1) := by
    rw [← hpow, Nat.mul_comm (2 ^ (L + 1)), ← Nat.mul_assoc, Nat.add_comm]
  have hW0 : lo.toNat / 2 ^ (L + 1) ||| hi.toNat * 2 ^ (63 - L) =
      (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (L + 1) := by
    rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hlt, hV,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.mul_comm, Nat.add_comm]
  have hmod : (hi.toNat * 2 ^ 64 + lo.toNat) % 2 ^ (L + 1) = lo.toNat % 2 ^ (L + 1) := by
    rw [hV, Nat.add_mul_mod_self_right]
  have hW0lo : 2 ^ 63 ≤ (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (L + 1) := by
    rw [hV, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have : 2 ^ 63 ≤ hi.toNat * 2 ^ (63 - L) := by
      rw [show (2 : Nat) ^ 63 = 2 ^ L * 2 ^ (63 - L) by rw [← Nat.pow_add]; congr 1; omega]
      exact Nat.mul_le_mul_right _ hL1
    omega
  generalize (hi.toNat * 2 ^ 64 + lo.toNat) = V at hW0 hmod hW0lo ⊢
  have hsplit : V % 2 ^ (L + 1 + 1) = V % 2 ^ (L + 1) + 2 ^ (L + 1) * (V / 2 ^ (L + 1) % 2) := by
    rw [Nat.pow_succ, Nat.mod_mul]
  have hdiv : V / 2 ^ (L + 1 + 1) = V / 2 ^ (L + 1) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
  unfold ftiWin
  rw [BitVec.toNat_or, BitVec.toNat_or, hA, hB, hW0, hdiv, hsplit, hmod]
  have hp := Nat.two_pow_pos (L + 1)
  by_cases hs : lo.toNat % 2 ^ (L + 1) = 0
  · rw [ite_eq_left (hS.2 hs)]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero, hs, Nat.zero_add]
    refine ⟨hW0lo, trivial, ?_⟩
    constructor
    · intro h; rw [h]; simp
    · intro h
      rcases Nat.mul_eq_zero.1 h with h' | h'
      · omega
      · exact h'
  · rw [ite_eq_right (mt hS.1 hs)]
    simp only [show (1#64).toNat = 1 from rfl, fti_or_one]
    refine ⟨by omega, by omega, ?_⟩
    constructor
    · intro h; omega
    · intro h; omega

/-! ## binary64 -/

/-- `log2 (hi · 2^64 + lo) = log2 hi + 64` for `hi ≠ 0`. -/
theorem fti_log2_hi (lo hi : Nat) (hh : hi ≠ 0) (hlo : lo < 2 ^ 64) :
    Nat.log2 (hi * 2 ^ 64 + lo) = Nat.log2 hi + 64 := by
  obtain ⟨h1, h2⟩ := log2_bounds hh
  have e1 : 2 ^ (Nat.log2 hi + 64) = 2 ^ Nat.log2 hi * 2 ^ 64 := Nat.pow_add _ _ _
  have e2 : 2 ^ (Nat.log2 hi + 64 + 1) = 2 ^ (Nat.log2 hi + 1) * 2 ^ 64 := by
    rw [← Nat.pow_add]
  have a1 := Nat.mul_le_mul_right (2 ^ 64) h1
  have a2 : (hi + 1) * 2 ^ 64 ≤ 2 ^ (Nat.log2 hi + 1) * 2 ^ 64 := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at a2
  generalize 2 ^ 64 = B at *
  apply log2_eq_of_bounds
  · rw [e1]; omega
  · rw [e2]; omega

theorem fti_bnd64 (L : Nat) (h : L < 64) : (L + 1086) * 2 ^ 52 + 2 ^ (52 + 1) < 2 ^ 64 := by
  omega

/-- `ftiImpl` for binary64 (`__floatuntidf`'s core) is below `2^63`, and it is the model's
rounding of `hi · 2^64 + lo`, under any sign: the result's bits with the sign bit added. -/
theorem fti64_val (s : Bool) (lo hi : BitVec 64) :
    (ftiImpl 52 0x43d#64 0x47d#64 lo hi).toNat < 2 ^ 63 ∧
    Ieee754.Binary64.roundExact s (hi.toNat * 2 ^ 64 + lo.toNat) 0 =
      BitVec.ofNat 64 (Ieee754.Binary64.signBit s + (ftiImpl 52 0x43d#64 0x47d#64 lo hi).toNat) := by
  have hlx := lo.isLt
  have hhx := hi.isLt
  unfold ftiImpl
  by_cases hh : hi = 0#64
  · rw [ite_eq_left hh]
    have hh' : hi.toNat = 0 := by rw [hh]; rfl
    rw [hh', Nat.zero_mul, Nat.zero_add]
    by_cases hl : lo = 0#64
    · rw [ite_eq_left hl, hl]; cases s <;> exact ⟨by decide, rfl⟩
    · rw [ite_eq_right hl]
      have hm : lo.toNat ≠ 0 := fun h => hl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      rw [ftiSearch_eq _ _ hm]
      obtain ⟨h1, h2⟩ := log2_bounds hm
      have hL : Nat.log2 lo.toNat < 64 := (Nat.log2_lt hm).2 hlx
      generalize hLd : Nat.log2 lo.toNat = L at h1 h2 hL
      have hk : (BitVec.ofNat 64 (63 - L)).toNat = 63 - L := by rw [BitVec.toNat_ofNat]; omega
      have hpow : 2 ^ L * 2 ^ (63 - L) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
      have hpow1 : 2 ^ (L + 1) * 2 ^ (63 - L) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
      have hN1 : 2 ^ 63 ≤ lo.toNat * 2 ^ (63 - L) := hpow ▸ Nat.mul_le_mul_right _ h1
      have hN2 : lo.toNat * 2 ^ (63 - L) < 2 ^ 64 :=
        hpow1 ▸ Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
      have htop : (lo <<< ((BitVec.ofNat 64 (63 - L)).toNat % 64)).toNat = lo.toNat * 2 ^ (63 - L) := by
        rw [hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : 63 - L < 64),
          Nat.mod_eq_of_lt hN2]
      have hE : (0x43d#64 - BitVec.ofNat 64 (63 - L)).toNat = L + 1022 := by
        rw [BitVec.toNat_sub, hk]; simp only [BitVec.toNat_ofNat]; omega
      unfold ftiLoK
      rw [ftiTail_toNat 52 (Or.inl rfl) _ _ _ (by rw [htop]; exact hN1)
          (by rw [hE]; simp only [Nat.reducePow, Nat.reduceAdd]; omega), hE, htop,
        ← roundExact_mul_pow s lo.toNat 0 (63 - L),
        roundExact_normal s (P := 63) _ (by omega) hN1 hN2 (by omega)]
      have hB : ((0 : Int) - ((63 - L : Nat) : Int) + ((63 : Nat) : Int) + 1022).toNat = L + 1022 := by
        omega
      rw [hB, show (63 : Nat) - 52 = 11 from rfl]
      have hb := shiftRightRNE_le (lo.toNat * 2 ^ (63 - L)) 11
      rw [ite_eq_right (by simp only [Nat.reducePow] at hb hN2 ⊢; omega)]
      refine ⟨?_, rfl⟩
      simp only [Nat.reducePow] at hb hN2 ⊢
      omega
  · rw [ite_eq_right hh]
    have hm : hi.toNat ≠ 0 := fun h => hh (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    rw [ftiSearch_eq _ _ hm]
    obtain ⟨hw1, hw2, hw3⟩ := ftiWin_val lo hi hm
    have hlog := fti_log2_hi lo.toNat hi.toNat hm hlx
    obtain ⟨h1, h2⟩ := log2_bounds hm
    have hL : Nat.log2 hi.toNat < 64 := (Nat.log2_lt hm).2 hhx
    generalize hLd : Nat.log2 hi.toNat = L at h1 h2 hL hw1 hw2 hw3 hlog
    generalize hW : ftiWin lo hi (BitVec.ofNat 64 (63 - L)) = W at hw1 hw2 hw3
    have hV0 : hi.toNat * 2 ^ 64 + lo.toNat ≠ 0 := by have := Nat.two_pow_pos 64; omega
    obtain ⟨hV1, hV2⟩ := log2_bounds hV0
    rw [hlog] at hV1 hV2
    have hE : (0x47d#64 - BitVec.ofNat 64 (63 - L)).toNat = L + 1086 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    unfold ftiHiK
    rw [hW, ftiTail_toNat 52 (Or.inl rfl) _ _ _ hw1
        (by rw [hE]; have := fti_bnd64 L hL; omega), hE,
      fti_sRNE_sticky _ _ 11 (L + 1) (by decide) hw2 hw3,
      roundExact_normal s (P := L + 64) _ (by omega) hV1 hV2 (by omega)]
    have hB : ((0 : Int) + ((L + 64 : Nat) : Int) + 1022).toNat = L + 1086 := by omega
    rw [hB, show L + 64 - 52 = 11 + (L + 1) by omega]
    have hb := shiftRightRNE_le (hi.toNat * 2 ^ 64 + lo.toNat) (11 + (L + 1))
    have hq : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (11 + (L + 1)) < 2 ^ 53 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rw [← Nat.pow_add, show 53 + (11 + (L + 1)) = (L + 64 + 1) by omega]; exact hV2
    rw [ite_eq_right (by omega)]
    refine ⟨?_, rfl⟩
    clear hV1 hV2 hw1 hw2 hw3 h1 h2 hlog
    omega

/-! ## binary32 -/

/-- `Binary32.roundExact` of an integer with `24 ≤ log2 m ≤ 127`: the exponent field
`log2 m + 126` plus the rounded significand (a carry rolls into the exponent field, up to
the infinity's `255` from `2^128 - 2^103`). -/
theorem fti_roundExact32 (s : Bool) (m : Nat) (hm : m ≠ 0) (hL1 : 24 ≤ Nat.log2 m)
    (hL2 : Nat.log2 m ≤ 127) :
    Ieee754.Binary32.roundExact s m 0 = BitVec.ofNat 32 (Ieee754.Binary32.signBit s +
      ((Nat.log2 m + 126) * 2 ^ 23 + shiftRightRNE m (Nat.log2 m - 23))) := by
  obtain ⟨h1, h2⟩ := log2_bounds hm
  generalize hLd : Nat.log2 m = L at *
  have hlo : 2 ^ 23 ≤ shiftRightRNE m (L - 23) := by
    refine Nat.le_trans ?_ (Ieee754.Binary64.shiftRightRNE_ge _ _)
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add,
      show 23 + (L - 23) = L by omega]
    exact h1
  have hhi : shiftRightRNE m (L - 23) ≤ 2 ^ 24 := by
    refine Nat.le_trans (shiftRightRNE_le _ _) ?_
    have : m / 2 ^ (L - 23) < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show 24 + (L - 23) = L + 1 by omega]
      exact h2
    omega
  unfold Ieee754.Binary32.roundExact
  rw [ite_eq_right hm, hLd]
  have hq : Ieee754.Binary32.quantum ((L : Int) + 0) = (L : Int) - 23 := by
    unfold Ieee754.Binary32.quantum; omega
  simp only [hq]
  rw [ite_eq_right (show ¬ ((L : Int) - 23 ≤ 0) by omega),
    show ((L : Int) - 23 - 0).toNat = L - 23 by omega]
  unfold Ieee754.Binary32.pack
  by_cases hc : shiftRightRNE m (L - 23) = 2 ^ 24
  · rw [ite_eq_left hc, ite_eq_right (by omega), hc]
    by_cases hinf : (255 : Int) ≤ (L : Int) - 23 + 1 + 150
    · rw [ite_eq_left hinf]
      unfold Ieee754.Binary32.infBits
      apply congrArg (BitVec.ofNat 32); omega
    · rw [ite_eq_right hinf]
      apply congrArg (BitVec.ofNat 32)
      rw [show ((L : Int) - 23 + 1 + 150).toNat = L + 128 by omega]
      omega
  · rw [ite_eq_right hc, ite_eq_right (by omega),
      ite_eq_right (show ¬ ((255 : Int) ≤ (L : Int) - 23 + 150) by omega)]
    apply congrArg (BitVec.ofNat 32)
    rw [show ((L : Int) - 23 + 150).toNat = L + 127 by omega]
    omega

theorem fti_bnd32 (L c : Nat) (h : L < 64) (hc : c ≤ 190) :
    (L + c) * 2 ^ 23 + 2 ^ (23 + 1) < 2 ^ 64 := by
  omega

/-- `ftiImpl` for binary32 (`__floatuntisf`'s core) is below `2^31`, and it is the model's
rounding of `hi · 2^64 + lo`, under any sign: the result's bits with the sign bit added. -/
theorem fti32_val (s : Bool) (lo hi : BitVec 64) :
    (ftiImpl 23 0xbd#64 0xfd#64 lo hi).toNat < 2 ^ 31 ∧
    Ieee754.Binary32.roundExact s (hi.toNat * 2 ^ 64 + lo.toNat) 0 =
      BitVec.ofNat 32 (Ieee754.Binary32.signBit s + (ftiImpl 23 0xbd#64 0xfd#64 lo hi).toNat) := by
  have hlx := lo.isLt
  have hhx := hi.isLt
  unfold ftiImpl
  by_cases hh : hi = 0#64
  · rw [ite_eq_left hh]
    have hh' : hi.toNat = 0 := by rw [hh]; rfl
    rw [hh', Nat.zero_mul, Nat.zero_add]
    by_cases hl : lo = 0#64
    · rw [ite_eq_left hl, hl]; cases s <;> exact ⟨by decide, rfl⟩
    · rw [ite_eq_right hl]
      have hm : lo.toNat ≠ 0 := fun h => hl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      rw [ftiSearch_eq _ _ hm]
      obtain ⟨h1, h2⟩ := log2_bounds hm
      have hL : Nat.log2 lo.toNat < 64 := (Nat.log2_lt hm).2 hlx
      rw [roundExact32_int s lo.toNat 63 hm (by omega) (by decide) (by omega)]
      generalize hLd : Nat.log2 lo.toNat = L at h1 h2 hL
      have hk : (BitVec.ofNat 64 (63 - L)).toNat = 63 - L := by rw [BitVec.toNat_ofNat]; omega
      have hpow : 2 ^ L * 2 ^ (63 - L) = 2 ^ 63 := by rw [← Nat.pow_add]; congr 1; omega
      have hpow1 : 2 ^ (L + 1) * 2 ^ (63 - L) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
      have hN1 : 2 ^ 63 ≤ lo.toNat * 2 ^ (63 - L) := hpow ▸ Nat.mul_le_mul_right _ h1
      have hN2 : lo.toNat * 2 ^ (63 - L) < 2 ^ 64 :=
        hpow1 ▸ Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
      have htop : (lo <<< ((BitVec.ofNat 64 (63 - L)).toNat % 64)).toNat = lo.toNat * 2 ^ (63 - L) := by
        rw [hk, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : 63 - L < 64),
          Nat.mod_eq_of_lt hN2]
      have hE : (0xbd#64 - BitVec.ofNat 64 (63 - L)).toNat = L + 126 := by
        rw [BitVec.toNat_sub, hk]; simp only [BitVec.toNat_ofNat]; omega
      unfold ftiLoK
      have hb := fti_bnd32 L 126 hL (by decide)
      rw [ftiTail_toNat 23 (Or.inr rfl) _ _ _ (by rw [htop]; exact hN1) (by rw [hE]; exact hb),
        hE, htop]
      refine ⟨?_, rfl⟩
      have := shiftRightRNE_le (lo.toNat * 2 ^ (63 - L)) (63 - 23)
      simp only [Nat.reducePow, Nat.reduceSub] at this hN2 ⊢
      omega
  · rw [ite_eq_right hh]
    have hm : hi.toNat ≠ 0 := fun h => hh (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    rw [ftiSearch_eq _ _ hm]
    obtain ⟨hw1, hw2, hw3⟩ := ftiWin_val lo hi hm
    have hlog := fti_log2_hi lo.toNat hi.toNat hm hlx
    obtain ⟨h1, h2⟩ := log2_bounds hm
    have hL : Nat.log2 hi.toNat < 64 := (Nat.log2_lt hm).2 hhx
    have hV0 : hi.toNat * 2 ^ 64 + lo.toNat ≠ 0 := by have := Nat.two_pow_pos 64; omega
    rw [fti_roundExact32 s _ hV0 (by omega) (by omega), hlog]
    generalize hLd : Nat.log2 hi.toNat = L at h1 h2 hL hw1 hw2 hw3 hlog
    generalize hW : ftiWin lo hi (BitVec.ofNat 64 (63 - L)) = W at hw1 hw2 hw3
    have hE : (0xfd#64 - BitVec.ofNat 64 (63 - L)).toNat = L + 190 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    unfold ftiHiK
    have hb := fti_bnd32 L 190 hL (by decide)
    rw [hW, ftiTail_toNat 23 (Or.inr rfl) _ _ _ hw1 (by rw [hE]; exact hb), hE,
      fti_sRNE_sticky _ _ 40 (L + 1) (by decide) hw2 hw3,
      show L + 64 - 23 = 40 + (L + 1) by omega, show L + 64 + 126 = L + 190 by omega]
    refine ⟨?_, rfl⟩
    have hb2 := shiftRightRNE_le (hi.toNat * 2 ^ 64 + lo.toNat) (40 + (L + 1))
    have hq : (hi.toNat * 2 ^ 64 + lo.toNat) / 2 ^ (40 + (L + 1)) < 2 ^ 24 := by
      obtain ⟨-, hV2⟩ := log2_bounds hV0
      rw [hlog] at hV2
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rw [← Nat.pow_add, show 24 + (40 + (L + 1)) = L + 64 + 1 by omega]; exact hV2
    have : (L + 190) * 2 ^ 23 + 2 ^ 24 ≤ 255 * 2 ^ 23 := by omega
    omega

/-! ## The signed conversions -/

theorem fti_slt (hi : BitVec 64) : (-1#64).slt hi = decide (hi.toNat < 2 ^ 63) := by
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond hi]
  have : (-1#64).toInt = -1 := by decide
  rw [this]
  apply decide_eq_decide.2
  split <;> omega

/-- The halves `ftiAbsHi`, `ftiAbsLo` hold `|i|` for the `i128` `hi:lo`. -/
theorem fti_abs (lo hi : BitVec 64) :
    (ftiAbsHi lo hi).toNat * 2 ^ 64 + (ftiAbsLo lo hi).toNat = (hi ++ lo).toInt.natAbs := by
  have hlx := lo.isLt
  have hhx := hi.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_append_eq_mul_add]
  unfold ftiAbsHi ftiAbsLo
  rw [fti_slt]
  simp only [Nat.reduceAdd, Nat.reducePow]
  by_cases hs : hi.toNat < 2 ^ 63
  · simp only [decide_eq_true hs, ↓reduceIte]
    rw [ite_eq_left (show 2 * (hi.toNat * 18446744073709551616 + lo.toNat) <
      340282366920938463463374607431768211456 by omega)]
    omega
  · simp only [decide_eq_false hs, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right (show ¬ 2 * (hi.toNat * 18446744073709551616 + lo.toNat) <
      340282366920938463463374607431768211456 by omega)]
    by_cases hl : lo = 0#64
    · rw [ite_eq_left hl, hl]
      have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
      rw [BitVec.toNat_sub, BitVec.toNat_neg, h0]
      omega
    · rw [ite_eq_right hl]
      have hl' : lo.toNat ≠ 0 := fun h => hl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      rw [BitVec.toNat_sub, BitVec.toNat_neg, BitVec.toNat_neg,
        show (1#64 : BitVec 64).toNat = 1 from rfl]
      omega

theorem fti_neg (lo hi : BitVec 64) :
    decide ((hi ++ lo).toInt < 0) = decide (2 ^ 63 ≤ hi.toNat) := by
  have hlx := lo.isLt
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_append_eq_mul_add]
  apply decide_eq_decide.2
  split <;> omega

/-- `x &&& 2^k` for `x < 2^(k+1)`: bit `k` of `x`. -/
theorem fti_and_pow (x k : Nat) (hx : x < 2 ^ (k + 1)) :
    x &&& 2 ^ k = if 2 ^ k ≤ x then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  have hb : x.testBit k = decide (2 ^ k ≤ x) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply decide_eq_decide.2
    have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ ..
    have hp := Nat.two_pow_pos k
    constructor
    · intro h
      have h1 : 1 ≤ x / 2 ^ k := by
        rcases Nat.eq_zero_or_pos (x / 2 ^ k) with h0 | h0
        · rw [h0] at h; simp at h
        · exact h0
      exact (Nat.le_div_iff_mul_le hp).1 h1 |> fun h' => by omega
    · intro h
      have h1 : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hp).2 (by omega)
      have h3 : x / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by omega)
      omega
  by_cases hik : k = i
  · subst hik
    rw [hb]
    split <;> simp_all
  · simp only [hik, decide_false, Bool.and_false]
    split
    · rw [Nat.testBit_two_pow]; simp [hik]
    · simp

end Builtins.Float
