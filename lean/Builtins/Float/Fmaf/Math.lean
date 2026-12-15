import Builtins.Float.Fmaf.Fields

/-!
# `fmaf`, layer 2: the transcription is the model

`fmafImpl_eq`: `fmafImpl a b c` (`Builtins/Float/Fmaf/Impl.lean`) is `fmafResult` of the
`f32`s in the low halves of `a`, `b`, `c`: `Binary32.fma`, zero-extended, or the quiet NaN
`0x7fc00000` where it is NaN. `fmafImpl_agrees` restates it as the spec's post.

* `fmaf_finite_eq`: finite operands (`x`, `y` nonzero, `z` finite or zero), through either
  path to `fmafMain` (the normal operands' significands, or `fmafUnpack`'s): the model's
  `fmafModel` (`fmaf_main_eq`, `Builtins/Float/Fmaf/Main.lean`), which is `Binary32.fma`
  there (`fmaf_model_fma`) and never NaN;
* the special operands, case by case against `Binary32.fma`'s special cases;
* the entry's test: an exponent field `0` or `255` (`fmaf_special_a`, `fmaf_special_b`).
-/

namespace Builtins.Float.Fmaf

open Ieee754
open Ieee754.Binary64 (signed mulValue)

/-- What the bytecode returns: `Binary32.fma`, zero-extended, or `0x7fc00000` for a NaN. -/
def fmafResult (x y z : Binary32.Bits) : BitVec 64 :=
  if Binary32.isNaN (Binary32.fma x y z) then 0x7fc00000#64 else (Binary32.fma x y z).setWidth 64

/-- The unpacked significand of a finite magnitude `M` (exponent and fraction fields). -/
def uM (M : Nat) : Nat := if M / 2 ^ 23 = 0 then M % 2 ^ 23 else 2 ^ 23 + M % 2 ^ 23

/-- Its biased exponent, `1` for a subnormal or zero. -/
def uE (M : Nat) : Nat := if M / 2 ^ 23 = 0 then 1 else M / 2 ^ 23

theorem fmaf_decode_fin (x : Binary32.Bits) (h1 : 0 < x.toNat % 2 ^ 31)
    (h2 : x.toNat % 2 ^ 31 < 0x7f800000) :
    Binary32.decode x = .finite (Binary32.sign x) (uM (x.toNat % 2 ^ 31))
      ((uE (x.toNat % 2 ^ 31) : Int) - 150) := by
  unfold uM uE
  by_cases h : x.toNat % 2 ^ 31 < 2 ^ 23
  · rw [decodeSf_sub x h1 h, ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 1
    · omega
  · rw [decodeSf_normal x (by omega) h2, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem fmaf_zeroBits_not_nan (s : Bool) : Binary32.isNaN (Binary32.zeroBits s) = false := by
  cases s <;> decide

theorem fmafModel_not_nan (sp sc : Bool) (P mc : Nat) (eP eC : Int) :
    Binary32.isNaN (fmafModel sp P eP sc mc eC) = false := by
  unfold fmafModel
  split
  · exact fmaf_rx_not_nan _ _ _
  · simp only
    split
    · exact fmaf_zeroBits_not_nan _
    · exact fmaf_rx_not_nan _ _ _

/-- On finite operands (`x`, `y` nonzero, `z` finite or zero) `Binary32.fma` is `fmafModel`
of the unpacked fields. -/
theorem fmaf_model_fma (x y z : Binary32.Bits) (hx1 : 0 < x.toNat % 2 ^ 31)
    (hx2 : x.toNat % 2 ^ 31 < 0x7f800000) (hy1 : 0 < y.toNat % 2 ^ 31)
    (hy2 : y.toNat % 2 ^ 31 < 0x7f800000) (hz : z.toNat % 2 ^ 31 < 0x7f800000) :
    Binary32.fma x y z =
      fmafModel (Binary32.sign x ^^ Binary32.sign y) (uM (x.toNat % 2 ^ 31) * uM (y.toNat % 2 ^ 31))
        ((uE (x.toNat % 2 ^ 31) : Int) + uE (y.toNat % 2 ^ 31) - 300) (Binary32.sign z)
        (uM (z.toNat % 2 ^ 31)) ((uE (z.toNat % 2 ^ 31) : Int) - 150) := by
  unfold Binary32.fma
  rw [fmaf_decode_fin x hx1 hx2, fmaf_decode_fin y hy1 hy2]
  simp only [mulValue]
  unfold fmafModel
  by_cases hz0 : z.toNat % 2 ^ 31 = 0
  · rw [decodeSf_zero z hz0, ite_eq_left (by unfold uM; rw [hz0]; rfl)]
    simp only
    congr 1; omega
  · have hm : uM (z.toNat % 2 ^ 31) ≠ 0 := by
      unfold uM; split <;> omega
    rw [fmaf_decode_fin z (by omega) hz, ite_eq_right hm]
    simp only
    rw [show ((uE (x.toNat % 2 ^ 31) : Int) - 150 + ((uE (y.toNat % 2 ^ 31) : Int) - 150)) =
      (uE (x.toNat % 2 ^ 31) : Int) + uE (y.toNat % 2 ^ 31) - 300 by omega]

/-- **Finite operands.** `fmafMain` of the unpacked fields is the result. -/
theorem fmaf_finite_eq (a b c : BitVec 64) (hx1 : 0 < fmafMag a) (hx2 : fmafMag a < 0x7f800000)
    (hy1 : 0 < fmafMag b) (hy2 : fmafMag b < 0x7f800000) (hz : fmafMag c < 0x7f800000) :
    fmafMain (BitVec.ofNat 64 (uM (fmafMag a))) (BitVec.ofNat 64 (uM (fmafMag b)))
        (BitVec.ofNat 64 (uM (fmafMag c)))
        (sgBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)))
        (sgBits (Binary32.sign (f32Arg c))) (BitVec.ofNat 64 (uE (fmafMag c)))
        (BitVec.ofNat 64 (uE (fmafMag b))) (BitVec.ofNat 64 (uE (fmafMag a))) =
      fmafResult (f32Arg a) (f32Arg b) (f32Arg c) := by
  have hu : ∀ M, M < 0x7f800000 → uM M < 2 ^ 24 ∧ 1 ≤ uE M ∧ uE M ≤ 254 ∧
      (uM M < 2 ^ 23 → uE M = 1) ∧ (0 < M → 1 ≤ uM M) := by
    intro M hM
    unfold uM uE
    split <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hu _ hx2
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hu _ hy2
  obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hu _ hz
  rw [fmaf_main_eq _ _ _ _ _ _ _ _ (ha5 hx1) ha1 (hb5 hy1) hb1 hc1 ha2 ha3 hb2 hb3 hc2 hc3 ha4 hb4 hc4]
  unfold fmafResult fmafMag at *
  rw [← fmaf_model_fma _ _ _ hx1 hx2 hy1 hy2 hz]
  rw [ite_eq_right (by rw [fmaf_model_fma _ _ _ hx1 hx2 hy1 hy2 hz, fmafModel_not_nan]; decide)]

/-! ## The special operands -/

theorem fmaf_nan_result {x y z : Binary32.Bits} (h : Binary32.fma x y z = Binary32.nanBits) :
    fmafResult x y z = 0x7fc00000#64 := by
  unfold fmafResult; rw [h]; rfl

/-- The result where the model gives a non-NaN pattern `r`. -/
theorem fmaf_result_of {x y z r : Binary32.Bits} (h : Binary32.fma x y z = r)
    (hr : Binary32.isNaN r = false) : fmafResult x y z = r.setWidth 64 := by
  unfold fmafResult; rw [h, hr]; rfl

theorem fmaf_inf_bits (s : Bool) :
    sgBits s ||| 0x7f800000#64 = (Binary32.infBits s).setWidth 64 := by
  cases s <;> decide

theorem fmaf_infBits_not_nan (s : Bool) : Binary32.isNaN (Binary32.infBits s) = false := by
  cases s <;> decide

theorem fmaf_zero_bits (s t : Bool) :
    sgBits s &&& sgBits t = (Binary32.zeroBits (s && t)).setWidth 64 := by
  cases s <;> cases t <;> decide

/-- A non-NaN operand decodes to a zero, a finite value or an infinity of its sign. -/
theorem fmaf_decode_cls (x : Binary32.Bits) (h : x.toNat % 2 ^ 31 ≤ 0x7f800000) :
    (x.toNat % 2 ^ 31 = 0 ∧ Binary32.decode x = .zero (Binary32.sign x)) ∨
    (0 < x.toNat % 2 ^ 31 ∧ x.toNat % 2 ^ 31 < 0x7f800000 ∧ ∃ m e, Binary32.decode x = .finite (Binary32.sign x) m e) ∨
    (x.toNat % 2 ^ 31 = 0x7f800000 ∧ Binary32.decode x = .inf (Binary32.sign x)) := by
  by_cases h0 : x.toNat % 2 ^ 31 = 0
  · exact Or.inl ⟨h0, decodeSf_zero x h0⟩
  · by_cases hi : x.toNat % 2 ^ 31 = 0x7f800000
    · exact Or.inr (Or.inr ⟨hi, decodeSf_inf x hi⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, _, _, fmaf_decode_fin x (by omega) (by omega)⟩)

theorem fmaf_c_bits (c : BitVec 64) : c <<< 32 >>> 32 = (f32Arg c).setWidth 64 := fmaf_zext c

/-- The special-operand block computes the result, for every input. -/
theorem fmaf_cold_eq (a b c : BitVec 64) :
    fmafCold a b c (sgBits (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)))
        (sgBits (Binary32.sign (f32Arg c))) (c >>> 23 &&& 0xff#64) (b >>> 23 &&& 0xff#64)
        (a >>> 23 &&& 0xff#64) =
      fmafResult (f32Arg a) (f32Arg b) (f32Arg c) := by
  have hMa := fmafMag_lt a
  have hMb := fmafMag_lt b
  have hMc := fmafMag_lt c
  have hA := fmaf_abs_toNat a
  have hB := fmaf_abs_toNat b
  have hC := fmaf_abs_toNat c
  unfold fmafMag at hMa hMb hMc hA hB hC
  generalize hx : f32Arg a = x at *
  generalize hy : f32Arg b = y at *
  generalize hz : f32Arg c = z at *
  unfold fmafCold fmafUnpack
  simp only []
  generalize hsx : Binary32.sign x = sx
  generalize hsy : Binary32.sign y = sy
  generalize hsz : Binary32.sign z = sz
  -- NaN operands
  by_cases nx : 0x7f800000#64 < a &&& 0x7fffffff#64
  · rw [ite_eq_left nx]
    have : 0x7f800000 < x.toNat % 2 ^ 31 := by rw [BitVec.lt_def, hA] at nx; exact nx
    exact (fmaf_nan_result (by unfold Binary32.fma; rw [decodeSf_nan x this]; rfl)).symm
  rw [ite_eq_right nx]
  have nx' : x.toNat % 2 ^ 31 ≤ 0x7f800000 := by
    rw [BitVec.lt_def, hA, show (0x7f800000#64).toNat = 0x7f800000 from rfl] at nx; omega
  by_cases ny : 0x7f800000#64 < b &&& 0x7fffffff#64
  · rw [ite_eq_left ny]
    have : 0x7f800000 < y.toNat % 2 ^ 31 := by rw [BitVec.lt_def, hB] at ny; exact ny
    refine (fmaf_nan_result ?_).symm
    unfold Binary32.fma; rw [decodeSf_nan y this]
    cases Binary32.decode x <;> rfl
  rw [ite_eq_right ny]
  have ny' : y.toNat % 2 ^ 31 ≤ 0x7f800000 := by
    rw [BitVec.lt_def, hB, show (0x7f800000#64).toNat = 0x7f800000 from rfl] at ny; omega
  by_cases nz : 0x7f800000#64 < c &&& 0x7fffffff#64
  · rw [ite_eq_left nz]
    have : 0x7f800000 < z.toNat % 2 ^ 31 := by rw [BitVec.lt_def, hC] at nz; exact nz
    refine (fmaf_nan_result ?_).symm
    unfold Binary32.fma; rw [decodeSf_nan z this]
    generalize mulValue (Binary32.decode x) (Binary32.decode y) = v
    cases v <;> rfl
  rw [ite_eq_right nz]
  have nz' : z.toNat % 2 ^ 31 ≤ 0x7f800000 := by
    rw [BitVec.lt_def, hC, show (0x7f800000#64).toNat = 0x7f800000 from rfl] at nz; omega
  have hia : (a &&& 0x7fffffff#64 = 0x7f800000#64) ↔ x.toNat % 2 ^ 31 = 0x7f800000 := by
    rw [← hA]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hib : (b &&& 0x7fffffff#64 = 0x7f800000#64) ↔ y.toNat % 2 ^ 31 = 0x7f800000 := by
    rw [← hB]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hic : (c &&& 0x7fffffff#64 = 0x7f800000#64) ↔ z.toNat % 2 ^ 31 = 0x7f800000 := by
    rw [← hC]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hza : (a &&& 0x7fffffff#64 = 0#64) ↔ x.toNat % 2 ^ 31 = 0 := by
    rw [← hA]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hzb : (b &&& 0x7fffffff#64 = 0#64) ↔ y.toNat % 2 ^ 31 = 0 := by
    rw [← hB]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hzc : (c &&& 0x7fffffff#64 = 0#64) ↔ z.toNat % 2 ^ 31 = 0 := by
    rw [← hC]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have dx := fmaf_decode_cls x nx'
  have dy := fmaf_decode_cls y ny'
  have dz := fmaf_decode_cls z nz'
  rw [hsx] at dx
  rw [hsy] at dy
  rw [hsz] at dz
  have hsg : ∀ s t : Bool, sgBits s ≠ sgBits t ↔ s ≠ t := by
    intro s t; cases s <;> cases t <;> decide
  -- an infinite `x`
  by_cases ia : x.toNat % 2 ^ 31 = 0x7f800000
  · rw [ite_eq_left (hia.2 ia)]
    have hdx : Binary32.decode x = .inf sx := by
      rcases dx with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
    unfold fmafInf
    by_cases zb : y.toNat % 2 ^ 31 = 0
    · rw [ite_eq_left (hzb.2 zb)]
      have hdy : Binary32.decode y = .zero sy := by
        rcases dy with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> first | omega | exact h
      exact (fmaf_nan_result (by unfold Binary32.fma; rw [hdx, hdy]; rfl)).symm
    rw [ite_eq_right (fun h => zb (hzb.1 h))]
    have hp : mulValue (Binary32.decode x) (Binary32.decode y) = .inf (sx ^^ sy) := by
      rw [hdx]
      rcases dy with ⟨h, -⟩ | ⟨-, -, m, e, h⟩ | ⟨-, h⟩
      · omega
      · rw [h]; rfl
      · rw [h]; rfl
    by_cases ic : z.toNat % 2 ^ 31 = 0x7f800000
    · have hdz : Binary32.decode z = .inf sz := by
        rcases dz with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
      rw [ite_eq_right (fun h => h (hic.2 ic))]
      by_cases hs : sgBits (sx ^^ sy) ≠ sgBits sz
      · rw [ite_eq_left hs]
        refine (fmaf_nan_result ?_).symm
        unfold Binary32.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_right ((hsg _ _).1 hs)]
      · rw [ite_eq_right hs, fmaf_inf_bits]
        have hs' : (sx ^^ sy) = sz := Classical.byContradiction fun h' => hs ((hsg _ _).2 h')
        refine (fmaf_result_of ?_ (fmaf_infBits_not_nan _)).symm
        unfold Binary32.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_left hs']
    · rw [ite_eq_left (fun h => ic (hic.1 h)), fmaf_inf_bits]
      refine (fmaf_result_of ?_ (fmaf_infBits_not_nan _)).symm
      unfold Binary32.fma; rw [hp]
      rcases dz with ⟨-, h⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h]
      · omega
  rw [ite_eq_right (fun h => ia (hia.1 h))]
  -- an infinite `y` (`x` zero or finite)
  by_cases ib : y.toNat % 2 ^ 31 = 0x7f800000
  · rw [ite_eq_left (hib.2 ib)]
    have hdy : Binary32.decode y = .inf sy := by
      rcases dy with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
    unfold fmafInf
    by_cases za : x.toNat % 2 ^ 31 = 0
    · rw [ite_eq_left (hza.2 za)]
      have hdx : Binary32.decode x = .zero sx := by
        rcases dx with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> first | omega | exact h
      exact (fmaf_nan_result (by unfold Binary32.fma; rw [hdx, hdy]; rfl)).symm
    rw [ite_eq_right (fun h => za (hza.1 h))]
    have hp : mulValue (Binary32.decode x) (Binary32.decode y) = .inf (sx ^^ sy) := by
      rw [hdy]
      rcases dx with ⟨h, -⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · omega
      · rw [h]; rfl
      · omega
    by_cases ic : z.toNat % 2 ^ 31 = 0x7f800000
    · have hdz : Binary32.decode z = .inf sz := by
        rcases dz with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
      rw [ite_eq_right (fun h => h (hic.2 ic))]
      by_cases hs : sgBits (sx ^^ sy) ≠ sgBits sz
      · rw [ite_eq_left hs]
        refine (fmaf_nan_result ?_).symm
        unfold Binary32.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_right ((hsg _ _).1 hs)]
      · rw [ite_eq_right hs, fmaf_inf_bits]
        have hs' : (sx ^^ sy) = sz := Classical.byContradiction fun h' => hs ((hsg _ _).2 h')
        refine (fmaf_result_of ?_ (fmaf_infBits_not_nan _)).symm
        unfold Binary32.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_left hs']
    · rw [ite_eq_left (fun h => ic (hic.1 h)), fmaf_inf_bits]
      refine (fmaf_result_of ?_ (fmaf_infBits_not_nan _)).symm
      unfold Binary32.fma; rw [hp]
      rcases dz with ⟨-, h⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h]
      · omega
  rw [ite_eq_right (fun h => ib (hib.1 h))]
  -- the product is zero or finite
  have hpz : x.toNat % 2 ^ 31 = 0 ∨ y.toNat % 2 ^ 31 = 0 →
      mulValue (Binary32.decode x) (Binary32.decode y) = .zero (sx ^^ sy) := by
    intro h0
    rcases dx with ⟨hx0, hx'⟩ | ⟨hx0, -, m, e, hx'⟩ | ⟨h, -⟩ <;>
      rcases dy with ⟨hy0, hy'⟩ | ⟨hy0, -, m', e', hy'⟩ | ⟨h', -⟩ <;>
      first | omega | (rw [hx', hy']; rfl)
  -- an infinite `z`
  by_cases ic : z.toNat % 2 ^ 31 = 0x7f800000
  · rw [ite_eq_left (hic.2 ic), fmaf_c_bits, hz]
    have hdz : Binary32.decode z = .inf sz := by
      rcases dz with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
    refine (fmaf_result_of ?_ (fmaf_not_nan_of_mag z (by omega))).symm
    unfold Binary32.fma
    rw [hdz]
    by_cases h0 : x.toNat % 2 ^ 31 = 0 ∨ y.toNat % 2 ^ 31 = 0
    · rw [hpz h0]
    · rcases dx with ⟨h, -⟩ | ⟨-, -, m, e, hx'⟩ | ⟨h, -⟩ <;>
        rcases dy with ⟨h', -⟩ | ⟨-, -, m', e', hy'⟩ | ⟨h', -⟩ <;>
        first | omega | (rw [hx', hy']; rfl)
  rw [ite_eq_right (fun h => ic (hic.1 h))]
  -- a zero product
  by_cases h0 : a &&& 0x7fffffff#64 = 0#64 ∨ b &&& 0x7fffffff#64 = 0#64
  · rw [ite_eq_left h0]
    have h0' : x.toNat % 2 ^ 31 = 0 ∨ y.toNat % 2 ^ 31 = 0 := by
      rcases h0 with h | h
      · exact Or.inl (hza.1 h)
      · exact Or.inr (hzb.1 h)
    by_cases zc : c &&& 0x7fffffff#64 = 0#64
    · rw [ite_eq_left zc, fmaf_zero_bits]
      have zc' := hzc.1 zc
      have hdz : Binary32.decode z = .zero sz := by
        rcases dz with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> first | omega | exact h
      refine (fmaf_result_of ?_ (fmaf_zeroBits_not_nan _)).symm
      unfold Binary32.fma; rw [hpz h0', hdz]
    · rw [ite_eq_right zc, fmaf_c_bits, hz]
      have hzc' : z.toNat % 2 ^ 31 ≠ 0 := fun h => zc (hzc.2 h)
      refine (fmaf_result_of ?_ (fmaf_not_nan_of_mag z (by omega))).symm
      unfold Binary32.fma; rw [hpz h0']
      rcases dz with ⟨h, -⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · omega
      · rw [h]
      · omega
  rw [ite_eq_right h0]
  -- finite operands
  have hxa : 0 < x.toNat % 2 ^ 31 := by
    have : ¬ x.toNat % 2 ^ 31 = 0 := fun h => h0 (Or.inl (hza.2 h)); omega
  have hyb : 0 < y.toNat % 2 ^ 31 := by
    have : ¬ y.toNat % 2 ^ 31 = 0 := fun h => h0 (Or.inr (hzb.2 h)); omega
  have hEa := fmaf_exp_toNat a
  have hEb := fmaf_exp_toNat b
  have hEc := fmaf_exp_toNat c
  unfold fmafMag at hEa hEb hEc
  rw [hx] at hEa
  rw [hy] at hEb
  rw [hz] at hEc
  have hua : fmafMag a = x.toNat % 2 ^ 31 := by unfold fmafMag; rw [hx]
  have hub : fmafMag b = y.toNat % 2 ^ 31 := by unfold fmafMag; rw [hy]
  have huc : fmafMag c = z.toNat % 2 ^ 31 := by unfold fmafMag; rw [hz]
  rw [fmaf_sig_toNat a _ (by rw [hEa, hua]) (by rw [hEa]; omega),
    fmaf_sig_toNat b _ (by rw [hEb, hub]) (by rw [hEb]; omega),
    fmaf_sig_toNat c _ (by rw [hEc, huc]) (by rw [hEc]; omega),
    fmaf_exp_val (a >>> 23 &&& 0xff#64) (by rw [hEa]; omega),
    fmaf_exp_val (b >>> 23 &&& 0xff#64) (by rw [hEb]; omega),
    fmaf_exp_val (c >>> 23 &&& 0xff#64) (by rw [hEc]; omega), hEa, hEb, hEc]
  have e1 := fmaf_finite_eq a b c (by rw [hua]; exact hxa) (by rw [hua]; omega)
    (by rw [hub]; exact hyb) (by rw [hub]; omega) (by rw [huc]; omega)
  rw [hx, hy, hz, hsx, hsy, hsz, hua, hub, huc] at e1
  unfold uM uE at e1
  rw [hua, hub, huc, ← e1]

/-! ## The entry -/

/-- A normal operand's exponent field (`1 ≤ E ≤ 254`): its unpacked exponent. -/
theorem fmaf_exp_normal (a : BitVec 64) (h1 : 1 ≤ fmafMag a / 2 ^ 23) (h2 : fmafMag a / 2 ^ 23 ≤ 254) :
    a >>> 23 &&& 0xff#64 = BitVec.ofNat 64 (uE (fmafMag a)) := by
  apply BitVec.eq_of_toNat_eq
  rw [fmaf_exp_toNat]
  unfold uE
  rw [ite_eq_right (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := fmafMag_lt a; omega)]

/-- A normal operand's significand with the implicit bit. -/
theorem fmaf_sig_normal (a : BitVec 64) (h1 : 1 ≤ fmafMag a / 2 ^ 23) :
    a &&& 0x7fffff#64 ||| 0x800000#64 = BitVec.ofNat 64 (uM (fmafMag a)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, fmaf_frac_toNat]
  unfold uM
  have hf : fmafMag a % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  rw [ite_eq_right (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 8388608 % 2 ^ 64 = 2 ^ 23 from rfl,
    Nat.or_two_pow_eq_add_of_lt hf,
    Nat.mod_eq_of_lt (show 2 ^ 23 + fmafMag a % 2 ^ 23 < 2 ^ 64 by omega)]
  omega

/-- **Layer 2.** The transcription is the model's result. -/
theorem fmafImpl_eq (a b c : BitVec 64) :
    fmafImpl a b c = fmafResult (f32Arg a) (f32Arg b) (f32Arg c) := by
  have hcold := fmaf_cold_eq a b c
  have hMa := fmafMag_lt a
  have hMb := fmafMag_lt b
  have hMc := fmafMag_lt c
  have hEa := fmaf_exp_toNat a
  have hEb := fmaf_exp_toNat b
  have hEc := fmaf_exp_toNat c
  unfold fmafImpl
  simp only []
  rw [fmaf_sign_xor, fmaf_sign_and]
  split
  · exact hcold
  split
  · exact hcold
  split
  · exact hcold
  rename_i h1 h2 h3
  have ea1 : 1 ≤ fmafMag a / 2 ^ 23 ∧ fmafMag a / 2 ^ 23 ≤ 254 := by
    generalize a >>> 23 &&& 0xff#64 = E at hEa h1
    have : E.toNat < 256 := by omega
    constructor <;> bv_omega
  have eb1 : 1 ≤ fmafMag b / 2 ^ 23 ∧ fmafMag b / 2 ^ 23 ≤ 254 := by
    generalize b >>> 23 &&& 0xff#64 = E at hEb h2
    have : E.toNat < 256 := by omega
    constructor <;> bv_omega
  have ec1 : 1 ≤ fmafMag c / 2 ^ 23 ∧ fmafMag c / 2 ^ 23 ≤ 254 := by
    generalize c >>> 23 &&& 0xff#64 = E at hEc h3
    have : E.toNat < 256 := by omega
    constructor <;> bv_omega
  rw [fmaf_sig_normal a ea1.1, fmaf_sig_normal b eb1.1, fmaf_sig_normal c ec1.1,
    fmaf_exp_normal a ea1.1 ea1.2, fmaf_exp_normal b eb1.1 eb1.2, fmaf_exp_normal c ec1.1 ec1.2]
  exact fmaf_finite_eq a b c (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **Layer 2**, as the spec's post: the result is zero-extended, and its low half agrees
with `Binary32.fma` (any quiet NaN for a NaN: the bytecode returns `0x7fc00000`). -/
theorem fmafImpl_agrees (a b c : BitVec 64) :
    (fmafImpl a b c).toNat < 2 ^ 32 ∧
      Binary32.AgreesQNaN (Binary32.fma (f32Arg a) (f32Arg b) (f32Arg c)) (f32Arg (fmafImpl a b c)) := by
  rw [fmafImpl_eq]
  unfold fmafResult Binary32.AgreesQNaN
  generalize Binary32.fma (f32Arg a) (f32Arg b) (f32Arg c) = m
  split
  · decide
  · refine ⟨by rw [setWidth32_toNat]; exact m.isLt, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [toNat_f32Arg, setWidth32_toNat]
    exact Nat.mod_eq_of_lt m.isLt

end Builtins.Float.Fmaf
