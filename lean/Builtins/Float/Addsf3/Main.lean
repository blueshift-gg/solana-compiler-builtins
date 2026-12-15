import Builtins.Float.Addsf3.Linear

/-!
# `__addsf3`, layer 2: a normal `x` from `2^-125` (proved)

`addsf_D_eq`: for `|x| ∈ [2^24, inf)` (exponent field `ex ≥ 2`) and any `y` with
`|y| ≤ |x|`, given `y`'s exponent `ey` and significand `my` as the code computes them
(`addsf_yrep`), the transcription's `addsfD` is the model's sum:

* the model (`addsf_model_main`): `+0` for a zero exact sum, else
  `roundExact s Zn (ey - 150)` for `Zn = mx·2^d ± my` (a zero `y` included: `Zn = mx·2^d`
  rounds back to `x`);
* `d > 25`: `x` (`addsf_far`);
* else `z = Zn·2^(38 - d)` (`addsf_z`): `roundExact s z (ex - 188)` is the same rounding
  (`addsf_roundExact_mul_pow`), computed by `addsf_cold` (`z < 2^60`, where `d ≤ 1`: a
  cancellation, exact) or `addsf_hot`.
-/

namespace Builtins.Float.Addsf3

open Ieee754
open Ieee754.Binary64 (shiftRightRNE)

/-- `y` as the code takes it apart: exponent `ey ∈ [1, ex]`, significand `my < 2^24`,
ordered below `x`'s (`mx = 2^23 + f`), and the model's view of it: a zero (`my = 0`) or
the finite `my·2^(ey - 150)`. -/
structure addsf_yrep (y : BitVec 64) (ex mx ey my : Nat) : Prop where
  ey1 : 1 ≤ ey
  ey2 : ey ≤ ex
  my1 : my < 2 ^ 24
  ord : ey = ex → my ≤ mx
  dec : (y.toNat % 2 ^ 31 = 0 ∧ my = 0) ∨
    (y.toNat % 2 ^ 31 ≠ 0 ∧ my ≠ 0 ∧
      Binary32.decode (y.setWidth 32) = .finite (addsf_sgn y.toNat) my ((ey : Int) - 150))

/-- The exact sum's magnitude `Zn = mx·2^d ± my`, `d = ex - ey`. -/
def addsf_Zn (add : Bool) (mx my d : Nat) : Nat := if add then mx * 2 ^ d + my else mx * 2 ^ d - my

theorem addsf_my_le {ex mx ey my : Nat} (hm1 : 2 ^ 23 ≤ mx) (hey : ey ≤ ex) (hmy : my < 2 ^ 24)
    (hord : ey = ex → my ≤ mx) : my ≤ mx * 2 ^ (ex - ey) := by
  by_cases h : ey = ex
  · subst h; simpa using hord rfl
  · have : 2 ≤ 2 ^ (ex - ey) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ ex - ey by omega)
      simpa using this
    have : mx * 2 ≤ mx * 2 ^ (ex - ey) := Nat.mul_le_mul_left _ this
    omega

/-- The model's sum for a normal `x` (`ex ∈ [2, 254]`, `mx = 2^23 + f`). -/
theorem addsf_model_main (x y : BitVec 64) (hy : y.toNat < 2 ^ 32)
    {ex mx ey my : Nat} (hex1 : 2 ≤ ex) (hex2 : ex ≤ 254) (hm1 : 2 ^ 23 ≤ mx) (hm2 : mx < 2 ^ 24)
    (hdx : Binary32.decode (x.setWidth 32) = .finite (addsf_sgn x.toNat) mx ((ex : Int) - 150))
    (hpat : x.setWidth 32 = BitVec.ofNat 32 (Binary32.signBit (addsf_sgn x.toNat) +
      (ex * 2 ^ 23 + (mx - 2 ^ 23))))
    (hy' : addsf_yrep y ex mx ey my) :
    Binary32.add (x.setWidth 32) (y.setWidth 32) =
      if addsf_Zn (decide (addsf_sgn x.toNat = addsf_sgn y.toNat)) mx my (ex - ey) = 0 then 0
      else Binary32.roundExact (addsf_sgn x.toNat)
        (addsf_Zn (decide (addsf_sgn x.toNat = addsf_sgn y.toNat)) mx my (ex - ey))
        ((ey : Int) - 150) := by
  obtain ⟨hey1, hey2, hmy, hord, hdec⟩ := hy'
  have hle := addsf_my_le hm1 hey2 hmy hord
  have hpos : 0 < mx * 2 ^ (ex - ey) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  rcases hdec with ⟨hya, hmy0⟩ | ⟨hya, hmy0, hdy⟩
  · -- `y` is a zero
    subst hmy0
    have hdy : Binary32.decode (y.setWidth 32) = .zero (Binary32.sign (y.setWidth 32)) :=
      addsf_decode_zero (by rw [addsf_f32_toNat y hy]; exact hya)
    have hm : Binary32.add (x.setWidth 32) (y.setWidth 32) = x.setWidth 32 := by
      unfold Binary32.add; rw [hdx, hdy]
    have hZ : addsf_Zn (decide (addsf_sgn x.toNat = addsf_sgn y.toNat)) mx 0 (ex - ey) =
        mx * 2 ^ (ex - ey) := by unfold addsf_Zn; split <;> omega
    rw [hm, hZ, ite_eq_right (by omega),
      show ((ey : Int) - 150) = ((ex : Int) - 150) - ((ex - ey : Nat) : Int) by omega,
      addsf_roundExact_mul_pow, addsf_roundExact_self _ hm1 hm2 (by omega) hex2, hpat]
  · have hP : mx * 2 ^ ((ex : Int) - 150 - min ((ex : Int) - 150) ((ey : Int) - 150)).toNat =
        mx * 2 ^ (ex - ey) := by
      rw [show ((ex : Int) - 150 - min ((ex : Int) - 150) ((ey : Int) - 150)).toNat = ex - ey by
        omega]
    have hQ : my * 2 ^ ((ey : Int) - 150 - min ((ex : Int) - 150) ((ey : Int) - 150)).toNat =
        my := by
      rw [show ((ey : Int) - 150 - min ((ex : Int) - 150) ((ey : Int) - 150)).toNat = 0 by
        omega, Nat.pow_zero, Nat.mul_one]
    have hmin : min ((ex : Int) - 150) ((ey : Int) - 150) = (ey : Int) - 150 := by omega
    rw [addsf_add_finite hdx hdy (mx * 2 ^ (ex - ey)) my hP hQ hle, hmin]
    unfold addsf_Zn
    by_cases hs : addsf_sgn x.toNat = addsf_sgn y.toNat
    · simp only [hs, decide_true, ↓reduceIte]
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## `z` as a number -/

/-- `Zn·2^(38 - d)` is the code's `z`. -/
theorem addsf_Zn_scale (add : Bool) {mx my d : Nat} (hd : d ≤ 38) :
    addsf_Zn add mx my d * 2 ^ (38 - d) =
      if add then mx * 2 ^ 38 + my * 2 ^ (38 - d) else mx * 2 ^ 38 - my * 2 ^ (38 - d) := by
  have h : mx * 2 ^ d * 2 ^ (38 - d) = mx * 2 ^ 38 := by
    rw [Nat.mul_assoc, ← Nat.pow_add, show d + (38 - d) = 38 by omega]
  unfold addsf_Zn
  cases add
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.sub_mul, h]
  · simp only [↓reduceIte]; rw [Nat.add_mul, h]

theorem addsf_small_le {my d : Nat} (hmy : my < 2 ^ 24) (hd : 2 ≤ d) (hd' : d ≤ 38) :
    my * 2 ^ (38 - d) < 2 ^ 60 := by
  calc my * 2 ^ (38 - d) < 2 ^ 24 * 2 ^ (38 - d) := Nat.mul_lt_mul_of_pos_right hmy (Nat.two_pow_pos _)
    _ ≤ 2 ^ 24 * 2 ^ 36 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ 60 := by decide

theorem addsf_small_le' {my d : Nat} (hmy : my < 2 ^ 24) (hd' : d ≤ 38) :
    my * 2 ^ (38 - d) < 2 ^ 62 := by
  calc my * 2 ^ (38 - d) < 2 ^ 24 * 2 ^ (38 - d) := Nat.mul_lt_mul_of_pos_right hmy (Nat.two_pow_pos _)
    _ ≤ 2 ^ 24 * 2 ^ 38 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ 62 := by decide

theorem addsf_big_bounds {mx : Nat} (hm1 : 2 ^ 23 ≤ mx) (hm2 : mx < 2 ^ 24) :
    2 ^ 61 ≤ mx * 2 ^ 38 ∧ mx * 2 ^ 38 < 2 ^ 62 :=
  ⟨by calc (2 : Nat) ^ 61 = 2 ^ 23 * 2 ^ 38 := by decide
      _ ≤ mx * 2 ^ 38 := Nat.mul_le_mul_right _ hm1,
   by calc mx * 2 ^ 38 < 2 ^ 24 * 2 ^ 38 := Nat.mul_lt_mul_of_pos_right hm2 (by decide)
      _ = 2 ^ 62 := by decide⟩

/-- Both terms of `z` are multiples of `2^k` for `k ≤ 38 - d`. -/
theorem addsf_Z_dvd (add : Bool) {mx my d k : Nat} (hk : k ≤ 38 - d) :
    (if add then mx * 2 ^ 38 + my * 2 ^ (38 - d) else mx * 2 ^ 38 - my * 2 ^ (38 - d)) % 2 ^ k
      = 0 := by
  have h1 : 2 ^ k ∣ mx * 2 ^ 38 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_left _ _)
  have h2 : 2 ^ k ∣ my * 2 ^ (38 - d) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_mul_left _ _)
  apply Nat.mod_eq_zero_of_dvd
  cases add
  · exact Nat.dvd_sub h1 h2
  · exact Nat.dvd_add h1 h2

/-! ## The main path -/

theorem addsf_toNat_d (x EY : BitVec 64) {ey : Nat} (hEY : EY.toNat = ey)
    (hey : ey ≤ x.toNat % 2 ^ 31 / 2 ^ 23) :
    ((x &&& 0x7fffffff#64) >>> 23 - EY).toNat = x.toNat % 2 ^ 31 / 2 ^ 23 - ey := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, addsf_toNat_shr23, hEY]; exact hey),
    addsf_toNat_shr23, hEY]

/-- **The main path**: `|x| ∈ [2^24, inf)`, `y` as the code takes it apart. -/
theorem addsf_D_eq (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32)
    (hx1 : 2 ^ 24 ≤ x.toNat % 2 ^ 31) (hx2 : x.toNat % 2 ^ 31 < 0x7f800000)
    {EY MY : BitVec 64} {ey my : Nat} (hEY : EY.toNat = ey) (hMY : MY.toNat = my)
    (hy' : addsf_yrep y (x.toNat % 2 ^ 31 / 2 ^ 23) (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23) ey my) :
    addsfD x (x &&& 0x80000000#64) (decide (x ^^^ y < 0x80000000#64)) (x &&& 0x7fffffff#64) EY MY
      = (Binary32.add (x.setWidth 32) (y.setWidth 32)).setWidth 64 := by
  have hxa := Nat.div_add_mod (x.toNat % 2 ^ 31) (2 ^ 23)
  have hfx := Nat.mod_lt (x.toNat % 2 ^ 31) (show 0 < 2 ^ 23 by decide)
  have hex1 : 2 ≤ x.toNat % 2 ^ 31 / 2 ^ 23 :=
    (Nat.le_div_iff_mul_le (by decide)).2 (by simpa using hx1)
  have hex2 : x.toNat % 2 ^ 31 / 2 ^ 23 ≤ 254 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa using hx2))
  have hdx : Binary32.decode (x.setWidth 32) = .finite (addsf_sgn x.toNat)
      (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23) (((x.toNat % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - 150) := by
    rw [addsf_decode_norm (by rw [addsf_f32_toNat x hx]; exact hx1)
      (by rw [addsf_f32_toNat x hx]; exact hx2), addsf_sign32 x hx, addsf_f32_toNat x hx]
  have hpat : x.setWidth 32 = BitVec.ofNat 32 (Binary32.signBit (addsf_sgn x.toNat) +
      (x.toNat % 2 ^ 31 / 2 ^ 23 * 2 ^ 23 + (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23 - 2 ^ 23))) := by
    rw [addsf_pattern x hx]
    refine addsf_ofNat32_congr (congrArg _ ?_)
    rw [Nat.add_sub_cancel_left]; exact (Nat.div_add_mod' _ _).symm
  have hmodel := addsf_model_main x y hy hex1 hex2 (by omega) (by omega) hdx hpat hy'
  have hexp := addsf_toNat_expF x
  have hd := addsf_toNat_d x EY hEY hy'.ey2
  have hfrac : x.toNat % 2 ^ 23 = x.toNat % 2 ^ 31 % 2 ^ 23 :=
    (Nat.mod_mod_of_dvd _ (by decide)).symm
  obtain ⟨hey1, hey2, hmy, hord, -⟩ := hy'
  have hsx := addsf_sign_reg x hx
  have hadd : decide (x ^^^ y < 0x80000000#64) = decide (addsf_sgn x.toNat = addsf_sgn y.toNat) :=
    decide_eq_decide.2 (addsf_xor_lt x y hx hy)
  rw [hsx, hadd]
  generalize decide (addsf_sgn x.toNat = addsf_sgn y.toNat) = add at hmodel ⊢
  have hself := addsf_self_reg x hx
  generalize hX : x.toNat % 2 ^ 31 = xa at *
  generalize hE : xa / 2 ^ 23 = ex at *
  generalize hF : xa % 2 ^ 23 = fx at *
  have hle := addsf_my_le (mx := 2 ^ 23 + fx) (by omega) hey2 hmy hord
  unfold addsfD
  simp only
  generalize (x &&& 0x7fffffff#64) >>> 23 - EY = dv at hd ⊢
  by_cases hfar : 25 < ex - ey
  · -- `y` is too small to matter: `x`
    rw [ite_eq_left (by rw [BitVec.lt_def, hd]; exact hfar), hmodel]
    have hZ : addsf_Zn add (2 ^ 23 + fx) my (ex - ey) ≠ 0 := by
      have : 2 ^ (ex - ey) ≥ 2 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ ex - ey by omega)
        simpa using this
      have : (2 ^ 23 + fx) * 2 ^ (ex - ey) ≥ (2 ^ 23 + fx) * 2 := Nat.mul_le_mul_left _ this
      unfold addsf_Zn; split <;> omega
    rw [ite_eq_right hZ]
    unfold addsf_Zn
    rw [addsf_far _ add (by omega) (by omega) hmy (by omega) hey1 (by omega),
      show ey + (ex - ey) = ex by omega, ← hpat, ← hself]
  · rw [ite_eq_right (by rw [BitVec.lt_def, hd]; exact hfar)]
    have hd25 : ex - ey ≤ 25 := by omega
    have hsc : my * 2 ^ (38 - (ex - ey)) ≤ (2 ^ 23 + fx) * 2 ^ 38 := by
      calc my * 2 ^ (38 - (ex - ey)) ≤ (2 ^ 23 + fx) * 2 ^ (ex - ey) * 2 ^ (38 - (ex - ey)) :=
            Nat.mul_le_mul_right _ hle
        _ = (2 ^ 23 + fx) * 2 ^ 38 := by
          rw [Nat.mul_assoc, ← Nat.pow_add, show ex - ey + (38 - (ex - ey)) = 38 by omega]
    have hz := addsf_z x MY dv add (by rw [hMY]; exact hmy) (by rw [hd]; exact hd25)
      (fun _ => by rw [hMY, hd, hfrac]; exact hsc)
    rw [hMY, hd, hfrac] at hz
    have hscale := addsf_Zn_scale add (mx := 2 ^ 23 + fx) (my := my) (show ex - ey ≤ 38 by omega)
    rw [← hscale] at hz
    generalize addsfZ x add MY dv = zb at hz ⊢
    have hmodel' : Binary32.add (x.setWidth 32) (y.setWidth 32) =
        if addsf_Zn add (2 ^ 23 + fx) my (ex - ey) = 0 then 0
        else Binary32.roundExact (addsf_sgn x.toNat)
          (addsf_Zn add (2 ^ 23 + fx) my (ex - ey) * 2 ^ (38 - (ex - ey))) ((ex : Int) - 188) := by
      rw [hmodel, show ((ex : Int) - 188) = ((ey : Int) - 150) - ((38 - (ex - ey) : Nat) : Int) by
        omega, addsf_roundExact_mul_pow]
    rw [hmodel']
    have hbig := addsf_big_bounds (mx := 2 ^ 23 + fx) (by omega) (by omega)
    have hsmall := addsf_small_le' hmy (d := ex - ey) (by omega)
    have hdvd := fun k (hk : k ≤ 38 - (ex - ey)) =>
      addsf_Z_dvd add (mx := 2 ^ 23 + fx) (my := my) (d := ex - ey) hk
    rw [← hscale] at hdvd
    generalize addsf_Zn add (2 ^ 23 + fx) my (ex - ey) = Zn at hz hdvd hscale ⊢
    have hZlt : Zn * 2 ^ (38 - (ex - ey)) < 2 ^ 63 := by
      rw [hscale]; cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    by_cases hcold : Zn * 2 ^ (38 - (ex - ey)) < 2 ^ 60
    · rw [ite_eq_left (by rw [BitVec.lt_def, hz]; simpa using hcold)]
      by_cases hZ0 : Zn = 0
      · subst hZ0
        rw [ite_eq_left rfl]
        have : zb = 0#64 := BitVec.eq_of_toNat_eq (by rw [hz]; simp)
        rw [this]
        rfl
      · rw [ite_eq_right hZ0]
        -- a cancellation: `d ≤ 1`
        have hpos : 0 < Zn * 2 ^ (38 - (ex - ey)) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
        have hd1 : ex - ey ≤ 1 := by
          by_cases h : ex - ey ≤ 1
          · exact h
          · have := addsf_small_le hmy (d := ex - ey) (by omega) (by omega)
            rw [hscale] at hcold
            cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcold <;> omega
        have h37 := hdvd 37 (by omega)
        have hg : ex ≤ 39 → (Zn * 2 ^ (38 - (ex - ey))) % 2 ^ (39 - ex) = 0 :=
          fun _ => hdvd (39 - ex) (by omega)
        rw [← hz] at h37 hg hcold hpos
        rw [addsf_cold _ zb (x &&& 0x7f800000#64) hexp hex1 hex2 (by
            have := Nat.div_add_mod zb.toNat (2 ^ 37)
            rw [h37] at this
            have : zb.toNat / 2 ^ 37 ≠ 0 := by intro h; rw [h] at this; omega
            have : 1 ≤ zb.toNat / 2 ^ 37 := Nat.pos_of_ne_zero this
            have : 2 ^ 37 * 1 ≤ 2 ^ 37 * (zb.toNat / 2 ^ 37) := Nat.mul_le_mul_left _ this
            omega) hcold h37 hg, hz]
    · rw [ite_eq_right (by rw [BitVec.lt_def, hz]; simpa using hcold)]
      have hZ0 : Zn ≠ 0 := by intro h; subst h; simp at hcold
      rw [ite_eq_right hZ0, ← hz]
      exact addsf_hot _ zb (x &&& 0x7f800000#64) hexp hex1 hex2 (by rw [hz]; omega)
        (by rw [hz]; exact hZlt)

end Builtins.Float.Addsf3
