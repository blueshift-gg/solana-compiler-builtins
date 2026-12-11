import Builtins.Float.Addsf3.Main
import Ieee754.Binary32.QNaN

/-!
# `__addsf3`, layer 2: the transcription is IEEE addition (proved)

`addsfImpl_agrees`: for all registers `a`, `b`, `addsfImpl a b` (the transcription of
`src/float/addsf3.rs`, `Builtins/Float/Addsf3/Impl.lean`) is below `2^32` and its low half
agrees with `Binary32.add` of the low halves of `a`, `b`, bit for bit (including the sign
of zero), or is a quiet NaN where the model's result is NaN (`Binary32.AgreesQNaN`).

* The operands zero-extended and ordered by magnitude: the model's sum is commutative
  (`addsf_add_comm`), so `addsfXY x y` with `|y| ≤ |x|` is enough.
* `x` zero (so both are), infinite or NaN: `addsf_special_agrees`. A NaN `x` (a NaN `y` makes
  `x` one too, being of larger magnitude) gives `|x|` with the quiet bit, a quiet NaN; `∞ - ∞`
  the quiet NaN `0x7fc00000`; an infinity `x`; `±0 + ±0` `x` or `+0`.
* `|x| < 2^24`: `addsf_linear_eq`. Else `addsf_D_eq`, with `y`'s exponent and significand
  as the code computes them (`addsf_yrep_lin`, `addsf_yrep_norm`).
-/

namespace Builtins.Float.Addsf3

open Ieee754

/-! ## `y` taken apart -/

/-- `|y| < 2^24` (exponent field 0 or 1): exponent 1, the magnitude as significand. -/
theorem addsf_yrep_lin (y : BitVec 64) (hy : y.toNat < 2 ^ 32) {ex mx : Nat} (hex : 2 ≤ ex)
    (hyl : y.toNat % 2 ^ 31 < 2 ^ 24) :
    addsf_yrep y ex mx 1 (y.toNat % 2 ^ 31) where
  ey1 := Nat.le_refl 1
  ey2 := by omega
  my1 := hyl
  ord := fun h => by omega
  dec := by
    by_cases h0 : y.toNat % 2 ^ 31 = 0
    · exact Or.inl ⟨h0, h0⟩
    · refine Or.inr ⟨h0, h0, ?_⟩
      rw [addsf_decode_lin (by rw [addsf_f32_toNat y hy]; exact h0)
        (by rw [addsf_f32_toNat y hy]; exact hyl), addsf_sign32 y hy, addsf_f32_toNat y hy]
      rfl

/-- `|y| ∈ [2^24, |x|]`: its exponent field and its significand with the implicit bit. -/
theorem addsf_yrep_norm (x y : BitVec 64) (hy : y.toNat < 2 ^ 32)
    (hy1 : 2 ^ 24 ≤ y.toNat % 2 ^ 31) (hle : y.toNat % 2 ^ 31 ≤ x.toNat % 2 ^ 31)
    (hx2 : x.toNat % 2 ^ 31 < 0x7f800000) :
    addsf_yrep y (x.toNat % 2 ^ 31 / 2 ^ 23) (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23)
      (y.toNat % 2 ^ 31 / 2 ^ 23) (2 ^ 23 + y.toNat % 2 ^ 31 % 2 ^ 23) where
  ey1 := (Nat.le_div_iff_mul_le (by decide)).2 (by simp only [Nat.reducePow] at *; omega)
  ey2 := Nat.div_le_div_right hle
  my1 := by have := Nat.mod_lt (y.toNat % 2 ^ 31) (show 0 < 2 ^ 23 by decide); omega
  ord := fun h => by
    have h1 := Nat.div_add_mod (y.toNat % 2 ^ 31) (2 ^ 23)
    have h2 := Nat.div_add_mod (x.toNat % 2 ^ 31) (2 ^ 23)
    rw [h] at h1
    omega
  dec := by
    refine Or.inr ⟨by omega, by omega, ?_⟩
    rw [addsf_decode_norm (by rw [addsf_f32_toNat y hy]; exact hy1)
      (by rw [addsf_f32_toNat y hy]; omega), addsf_sign32 y hy, addsf_f32_toNat y hy]

/-! ## Results -/

/-- What every result satisfies, for the model's value `m`. -/
def AddsfOk (m : Binary32.Bits) (r : BitVec 64) : Prop :=
  r.toNat < 2 ^ 32 ∧ Binary32.AgreesQNaN m (f32Arg r)

theorem addsf_ok_eq {m : Binary32.Bits} (hm : Binary32.isNaN m = false) :
    AddsfOk m (m.setWidth 64) := by
  refine ⟨by rw [BitVec.toNat_setWidth]; omega, ?_⟩
  unfold Binary32.AgreesQNaN f32Arg
  rw [hm]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem addsf_isNaN_finite {m : Binary32.Bits} {s : Bool} {n : Nat} {e : Int}
    (h : Binary32.decode m = .finite s n e) : Binary32.isNaN m = false := by
  unfold Binary32.isNaN; rw [h]; rfl

theorem addsf_isNaN_eq (m : Binary32.Bits) :
    Binary32.isNaN m = decide (0x7f800000 < m.toNat % 2 ^ 31) := by
  have hb : m.toNat % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  unfold Binary32.isNaN Binary32.decode
  simp only [addsf_biasedExp, addsf_fraction]
  generalize m.toNat % 2 ^ 31 = a at hb
  simp only [Nat.reducePow] at *
  by_cases h1 : a / 8388608 = 255
  · rw [ite_eq_left h1]
    by_cases h2 : a % 8388608 = 0
    · rw [ite_eq_left h2, decide_eq_false (by omega)]; rfl
    · rw [ite_eq_right h2, decide_eq_true (by omega)]; rfl
  · rw [ite_eq_right h1, decide_eq_false (by omega)]
    split
    · split <;> rfl
    · rfl

theorem addsf_pack_mag (s : Bool) {mant : Nat} (q : Int) (h : mant < 2 ^ 24) :
    (Binary32.pack s mant q).toNat % 2 ^ 31 ≤ 0x7f800000 := by
  have hsb := addsf_signBit_le s
  have hmod : ∀ v, v < 2 ^ 31 → (BitVec.ofNat 32 (Binary32.signBit s + v)).toNat % 2 ^ 31 = v := by
    intro v hv
    rw [BitVec.toNat_ofNat]
    unfold Binary32.signBit
    split <;> simp only [Nat.reducePow] at * <;> omega
  unfold Binary32.pack
  split
  · rw [hmod _ (by omega)]; omega
  · simp only
    split
    · unfold Binary32.infBits; rw [hmod _ (by decide)]; decide
    · rename_i hB
      have h1 : (q + 150).toNat * 2 ^ 23 ≤ 254 * 2 ^ 23 := Nat.mul_le_mul_right _ (by omega)
      have h2 : mant - 2 ^ 23 ≤ 2 ^ 23 - 1 := by omega
      have h3 : (q + 150).toNat * 2 ^ 23 + (mant - 2 ^ 23) ≤ 254 * 2 ^ 23 + (2 ^ 23 - 1) :=
        Nat.add_le_add h1 h2
      rw [Nat.add_assoc, hmod _ (Nat.lt_of_le_of_lt h3 (by decide))]
      exact Nat.le_trans h3 (by decide)

/-- `roundExact` never gives a NaN: its magnitude is at most `inf`. -/
theorem addsf_roundExact_not_nan (s : Bool) (N : Nat) (e : Int) :
    Binary32.isNaN (Binary32.roundExact s N e) = false := by
  rw [addsf_isNaN_eq, decide_eq_false_iff_not, Nat.not_lt]
  rw [addsf_roundExact_eq_roundMant]
  split
  · unfold Binary32.zeroBits Binary32.signBit; split <;> simp
  rename_i hN
  obtain ⟨hL1, hL2⟩ := Binary64.log2_bounds hN
  generalize hq : Binary32.quantum ((Nat.log2 N : Int) + e) = q
  have hq1 : (Nat.log2 N : Int) + e - 23 ≤ q := by rw [← hq]; unfold Binary32.quantum; omega
  have hmant : Binary64.roundMant N e q ≤ 2 ^ 24 := by
    unfold Binary64.roundMant
    split
    · rename_i hle
      calc N * 2 ^ (e - q).toNat ≤ (2 ^ (Nat.log2 N + 1) - 1) * 2 ^ (e - q).toNat :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ (Nat.log2 N + 1) * 2 ^ (e - q).toNat := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (Nat.log2 N + 1 + (e - q).toNat) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
    · rename_i hle
      have h1 := Binary64.shiftRightRNE_le N (q - e).toNat
      have h2 : N / 2 ^ (q - e).toNat < 2 ^ 24 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hL2 (Nat.pow_le_pow_right (by decide) (by omega))
      omega
  split
  · exact addsf_pack_mag s _ (by decide)
  · exact addsf_pack_mag s _ (by omega)

/-- The sum of two operands that are finite or zero is not a NaN. -/
theorem addsf_add_not_nan {a b : Binary32.Bits}
    (ha : (∃ t, Binary32.decode a = .zero t) ∨ ∃ t n e, Binary32.decode a = .finite t n e)
    (hb : (∃ t, Binary32.decode b = .zero t) ∨ ∃ t n e, Binary32.decode b = .finite t n e) :
    Binary32.isNaN (Binary32.add a b) = false := by
  have hz : ∀ t, Binary32.isNaN (Binary32.zeroBits t) = false := by intro t; cases t <;> decide
  unfold Binary32.add
  rcases ha with ⟨t, ht⟩ | ⟨t, n, e, ht⟩ <;> rcases hb with ⟨u, hu⟩ | ⟨u, m, f, hu⟩ <;>
    rw [ht, hu] <;> simp only
  · exact hz _
  · exact addsf_isNaN_finite hu
  · exact addsf_isNaN_finite ht
  · split
    · exact hz _
    · exact addsf_roundExact_not_nan _ _ _

/-! ## The main path -/

theorem addsf_main_eq (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (hx0 : x.toNat % 2 ^ 31 ≠ 0) (hx2 : x.toNat % 2 ^ 31 < 0x7f800000)
    (hle : y.toNat % 2 ^ 31 ≤ x.toNat % 2 ^ 31) :
    addsfMain x y = (Binary32.add (x.setWidth 32) (y.setWidth 32)).setWidth 64 := by
  unfold addsfMain
  simp only
  have hxa := addsf_toNat_abs x
  have hya := addsf_toNat_abs y
  by_cases hyl : y.toNat % 2 ^ 31 < 2 ^ 24
  · rw [ite_eq_left (by rw [BitVec.lt_def, hya]; simpa using hyl)]
    by_cases hxl : x.toNat % 2 ^ 31 < 2 ^ 24
    · rw [ite_eq_left (by rw [BitVec.lt_def, hxa]; simpa using hxl)]
      exact addsf_linear_eq x y hx hy hx0 hxl hle
    · rw [ite_eq_right (by rw [BitVec.lt_def, hxa]; simpa using hxl)]
      have hex : 2 ≤ x.toNat % 2 ^ 31 / 2 ^ 23 :=
        (Nat.le_div_iff_mul_le (by decide)).2 (by simp only [Nat.reducePow] at *; omega)
      exact addsf_D_eq x y hx hy (by omega) hx2 (ey := 1) rfl (addsf_my_lin y hyl)
        (addsf_yrep_lin y hy hex hyl)
  · rw [ite_eq_right (by rw [BitVec.lt_def, hya]; simpa using hyl)]
    have hMY : ((y &&& 0x7fffff#64) ||| 0x800000#64).toNat = 2 ^ 23 + y.toNat % 2 ^ 31 % 2 ^ 23 := by
      rw [addsf_toNat_or_imp, Nat.mod_mod_of_dvd _ (by decide)]
    exact addsf_D_eq x y hx hy (by omega) hx2 (addsf_toNat_shr23 y) hMY
      (addsf_yrep_norm x y hy (by omega) hle hx2)

/-! ## The special operands -/

theorem addsf_or_quiet {n : Nat} (h1 : 0x7f800000 < n) (h2 : n < 2 ^ 31) :
    0x7fc00000 ≤ n ||| 0x400000 ∧ n ||| 0x400000 < 2 ^ 31 := by
  have hq : n / 2 ^ 23 = 255 := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < 2 ^ 23 by decide)).2 (show n < 256 * 2 ^ 23 by
      simp only [Nat.reducePow] at *; omega)
    have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ 23 by decide)).2 (show 255 * 2 ^ 23 ≤ n by
      simp only [Nat.reducePow] at *; omega)
    omega
  have hn := Nat.div_add_mod n (2 ^ 23)
  rw [hq] at hn
  have hr := Nat.mod_lt n (show 0 < 2 ^ 23 by decide)
  generalize n % 2 ^ 23 = r at hn hr
  subst hn
  have hor : 2 ^ 23 * 255 + r ||| 0x400000 = 2 ^ 23 * 255 + (r ||| 0x400000) := by
    rw [Nat.two_pow_add_eq_or_of_lt hr, Nat.or_assoc,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.or_lt_two_pow hr (by decide))]
  rw [hor]
  have h3 : 0x400000 ≤ r ||| 0x400000 := Nat.right_le_or
  have h4 : r ||| 0x400000 < 2 ^ 23 := Nat.or_lt_two_pow hr (by decide)
  simp only [Nat.reducePow] at *
  omega

theorem addsf_special_ok (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (hs : 0x7f7fffff < x.toNat % 2 ^ 31 ∨ x.toNat % 2 ^ 31 = 0)
    (hle : y.toNat % 2 ^ 31 ≤ x.toNat % 2 ^ 31) :
    AddsfOk (Binary32.add (x.setWidth 32) (y.setWidth 32)) (addsfSpecial x y) := by
  have hxa := addsf_toNat_abs x
  have hya := addsf_toNat_abs y
  have hpx := addsf_pattern x hx
  have hpy := addsf_pattern y hy
  have hX := addsf_f32_toNat x hx
  have hY := addsf_f32_toNat y hy
  have hsx := addsf_sign32 x hx
  have hsy := addsf_sign32 y hy
  have hxor := addsf_xor_lt x y hx hy
  have hselfx := addsf_self_reg x hx
  unfold addsfSpecial
  simp only
  by_cases hnan : 0x7f800000 < x.toNat % 2 ^ 31
  · -- a NaN: `|x|` with the quiet bit
    rw [ite_eq_left (by rw [BitVec.lt_def, hxa]; exact hnan)]
    have hdx : Binary32.decode (x.setWidth 32) = .nan := addsf_decode_nan (by rw [hX]; exact hnan)
    have hm : Binary32.add (x.setWidth 32) (y.setWidth 32) = Binary32.nanBits := by
      unfold Binary32.add; rw [hdx]
    rw [hm]
    have hq := addsf_or_quiet hnan (Nat.mod_lt _ (by decide))
    have hv : ((x &&& 0x7fffffff#64) ||| 0x400000#64).toNat = x.toNat % 2 ^ 31 ||| 0x400000 := by
      rw [BitVec.toNat_or, hxa]; rfl
    refine ⟨by rw [hv]; omega, ?_⟩
    unfold Binary32.AgreesQNaN
    rw [show Binary32.isNaN Binary32.nanBits = true from by decide]
    simp only [↓reduceIte]
    unfold Binary32.isQuietNaN f32Arg
    rw [BitVec.toNat_setWidth, hv,
      Nat.mod_eq_of_lt (show x.toNat % 2 ^ 31 ||| 0x400000 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt hq.2]
    exact decide_eq_true hq.1
  rw [ite_eq_right (by rw [BitVec.lt_def, hxa]; exact hnan)]
  by_cases hinf : x.toNat % 2 ^ 31 = 0x7f800000
  · -- an infinity
    rw [ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hxa, hinf]; rfl))]
    have hdx : Binary32.decode (x.setWidth 32) = .inf (addsf_sgn x.toNat) := by
      rw [addsf_decode_inf (by rw [hX]; exact hinf), hsx]
    have hxi : x.setWidth 32 = Binary32.infBits (addsf_sgn x.toNat) := by
      rw [hpx, hinf]; rfl
    have hok : AddsfOk (x.setWidth 32) x := by
      conv => rhs; rw [hselfx]
      refine addsf_ok_eq ?_
      rw [hxi]; cases addsf_sgn x.toNat <;> decide
    by_cases hyi : y.toNat % 2 ^ 31 = 0x7f800000
    · have hdy : Binary32.decode (y.setWidth 32) = .inf (addsf_sgn y.toNat) := by
        rw [addsf_decode_inf (by rw [hY]; exact hyi), hsy]
      have hm : Binary32.add (x.setWidth 32) (y.setWidth 32) =
          if addsf_sgn x.toNat = addsf_sgn y.toNat then Binary32.infBits (addsf_sgn x.toNat)
          else Binary32.nanBits := by
        unfold Binary32.add; rw [hdx, hdy]
      rw [hm]
      by_cases hss : addsf_sgn x.toNat = addsf_sgn y.toNat
      · rw [ite_eq_left (hxor.2 hss), ite_eq_left hss, ← hxi]
        exact hok
      · rw [ite_eq_right (mt hxor.1 hss), ite_eq_right hss,
          ite_eq_left (BitVec.eq_of_toNat_eq (by rw [hya, hyi]; rfl))]
        exact ⟨by decide, by decide⟩
    · have hm : Binary32.add (x.setWidth 32) (y.setWidth 32) = Binary32.infBits (addsf_sgn x.toNat) := by
        unfold Binary32.add
        rw [hdx]
        by_cases hy0 : y.toNat % 2 ^ 31 = 0
        · rw [addsf_decode_zero (by rw [hY]; exact hy0)]
        · by_cases hyl : y.toNat % 2 ^ 31 < 2 ^ 24
          · rw [addsf_decode_lin (by rw [hY]; exact hy0) (by rw [hY]; exact hyl)]
          · rw [addsf_decode_norm (by rw [hY]; omega) (by rw [hY]; omega)]
      rw [hm, ← hxi]
      by_cases hss : addsf_sgn x.toNat = addsf_sgn y.toNat
      · rw [ite_eq_left (hxor.2 hss)]; exact hok
      · rw [ite_eq_right (mt hxor.1 hss),
          ite_eq_right (fun h => hyi (by rw [← hya, h]; rfl))]
        exact hok
  · -- both zero
    rw [ite_eq_right (fun h => hinf (by rw [← hxa, h]; rfl))]
    have hx0 : x.toNat % 2 ^ 31 = 0 := by omega
    have hy0 : y.toNat % 2 ^ 31 = 0 := by omega
    have hdx := addsf_decode_zero (p := x.setWidth 32) (by rw [hX]; exact hx0)
    have hdy := addsf_decode_zero (p := y.setWidth 32) (by rw [hY]; exact hy0)
    have hm : Binary32.add (x.setWidth 32) (y.setWidth 32) =
        Binary32.zeroBits (addsf_sgn x.toNat && addsf_sgn y.toNat) := by
      unfold Binary32.add; rw [hdx, hdy, hsx, hsy]
    rw [hm]
    have hz : ∀ t, Binary32.isNaN (Binary32.zeroBits t) = false := by intro t; cases t <;> decide
    by_cases hss : addsf_sgn x.toNat = addsf_sgn y.toNat
    · rw [ite_eq_left (hxor.2 hss), ← hss, Bool.and_self]
      have : x.setWidth 32 = Binary32.zeroBits (addsf_sgn x.toNat) := by rw [hpx, hx0]; rfl
      rw [← this]
      conv => rhs; rw [hselfx]
      refine addsf_ok_eq ?_
      rw [this]; exact hz _
    · rw [ite_eq_right (mt hxor.1 hss)]
      have : (addsf_sgn x.toNat && addsf_sgn y.toNat) = false := by
        revert hss
        cases addsf_sgn x.toNat <;> cases addsf_sgn y.toNat <;> decide
      rw [this]
      exact ⟨by decide, by decide⟩

/-! ## All operands -/

/-- The ordered operands. -/
theorem addsfXY_ok (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (hle : y.toNat % 2 ^ 31 ≤ x.toNat % 2 ^ 31) :
    AddsfOk (Binary32.add (x.setWidth 32) (y.setWidth 32)) (addsfXY x y) := by
  have hxa := addsf_toNat_abs x
  unfold addsfXY
  by_cases hs : 0x7f7fffff < x.toNat % 2 ^ 31 ∨ x.toNat % 2 ^ 31 = 0
  · rw [ite_eq_left (by
      rcases hs with h | h
      · exact Or.inl (by rw [BitVec.lt_def, hxa]; exact h)
      · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [hxa, h]; rfl)))]
    exact addsf_special_ok x y hx hy hs hle
  · rw [ite_eq_right (by
      rintro (h | h)
      · exact hs (Or.inl (by rw [BitVec.lt_def, hxa] at h; exact h))
      · exact hs (Or.inr (by rw [← hxa, h]; rfl)))]
    have hx2 : x.toNat % 2 ^ 31 < 0x7f800000 := by omega
    have hx0 : x.toNat % 2 ^ 31 ≠ 0 := by omega
    rw [addsf_main_eq x y hx hy hx0 hx2 hle]
    apply addsf_ok_eq
    have hfin : ∀ (p : BitVec 64), p.toNat < 2 ^ 32 → p.toNat % 2 ^ 31 < 0x7f800000 →
        (∃ t, Binary32.decode (p.setWidth 32) = .zero t) ∨
        ∃ t n e, Binary32.decode (p.setWidth 32) = .finite t n e := by
      intro p hp hp2
      have hP := addsf_f32_toNat p hp
      by_cases h0 : p.toNat % 2 ^ 31 = 0
      · exact Or.inl ⟨_, addsf_decode_zero (by rw [hP]; exact h0)⟩
      · by_cases hl : p.toNat % 2 ^ 31 < 2 ^ 24
        · exact Or.inr ⟨_, _, _, addsf_decode_lin (by rw [hP]; exact h0) (by rw [hP]; exact hl)⟩
        · exact Or.inr ⟨_, _, _, addsf_decode_norm (by rw [hP]; omega) (by rw [hP]; exact hp2)⟩
    exact addsf_add_not_nan (hfin x hx hx2) (hfin y hy (by omega))

theorem addsf_lo_toNat (a : BitVec 64) : (addsf_lo a).toNat = a.toNat % 2 ^ 32 :=
  zext32_toNat a

theorem addsf_lo_f32 (a : BitVec 64) : (addsf_lo a).setWidth 32 = f32Arg a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, addsf_lo_toNat, Nat.mod_mod, f32Arg, BitVec.toNat_setWidth]

theorem addsf_lo_abs (a : BitVec 64) : (addsf_lo a).toNat % 2 ^ 31 = a.toNat % 2 ^ 31 := by
  rw [addsf_lo_toNat, Nat.mod_mod_of_dvd _ (by decide)]

/-- **Layer 2 of `__addsf3`.** For all registers `a`, `b`: the transcription's result is
below `2^32`, and its low half is the model's `Binary32.add` of the low halves, or a quiet
NaN where that is NaN. -/
theorem addsfImpl_agrees (a b : BitVec 64) :
    (addsfImpl a b).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.add (f32Arg a) (f32Arg b)) (f32Arg (addsfImpl a b)) := by
  have hA := addsf_lo_toNat a
  have hB := addsf_lo_toNat b
  have ha : (addsf_lo a).toNat < 2 ^ 32 := by rw [hA]; exact Nat.mod_lt _ (by decide)
  have hb : (addsf_lo b).toNat < 2 ^ 32 := by rw [hB]; exact Nat.mod_lt _ (by decide)
  unfold addsfImpl
  by_cases h : a &&& 0x7fffffff#64 < b &&& 0x7fffffff#64
  · rw [ite_eq_left h]
    rw [BitVec.lt_def, addsf_toNat_abs, addsf_toNat_abs] at h
    have := addsfXY_ok (addsf_lo b) (addsf_lo a) hb ha (by
      rw [addsf_lo_abs, addsf_lo_abs]; omega)
    rw [addsf_lo_f32, addsf_lo_f32, addsf_add_comm] at this
    exact this
  · rw [ite_eq_right h]
    rw [BitVec.lt_def, addsf_toNat_abs, addsf_toNat_abs] at h
    have := addsfXY_ok (addsf_lo a) (addsf_lo b) ha hb (by
      rw [addsf_lo_abs, addsf_lo_abs]; omega)
    rw [addsf_lo_f32, addsf_lo_f32] at this
    exact this

end Builtins.Float.Addsf3
