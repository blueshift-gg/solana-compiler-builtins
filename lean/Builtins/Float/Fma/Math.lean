import Builtins.Float.Fma.Main
import Builtins.Float.Truncdfsf2Math
import Builtins.Float.Muldf3.Bits
import Ieee754.Binary64.Fma
import Ieee754.Binary64.MinMax

/-!
# `fma`, layer 2: the transcription is the model

`fmaImpl_eq`: `fmaImpl a b c` (`Builtins/Float/Fma/Impl.lean`) is `fmaResult a b c`:
`Binary64.fma`, or the quiet NaN `0x7ff8000000000000` where it is NaN. `fmaImpl_agrees`
restates it as the spec's post.

* `fma_finite_eq`: finite operands (`x`, `y` nonzero, `z` finite or zero), through either
  path to `fmaMain` (the normal operands' significands, or the special-operand block's
  unpacking): the model's `fmaModel` (`fma_main_eq`, `Builtins/Float/Fma/Main.lean`), which
  is `Binary64.fma` there (`fma_model_fma`) and never NaN;
* the special operands, case by case against `Binary64.fma`'s special cases (`fma_cold_eq`);
* the entry's test: a product of `(E + 1) & 0x7fe` over the three exponent fields `E`,
  zero exactly when one of them is `0` or `2047` (`fma_t_zero`).
-/

namespace Builtins.Float.Fma

open Ieee754
open Ieee754.Binary64 (signed mulValue roundMant)

-- `omega` certificates with 64-bit constants nest deeply.
set_option maxRecDepth 10000

/-- What the bytecode returns: `Binary64.fma`, or `0x7ff8000000000000` for a NaN. -/
def fmaResult (x y z : Binary64.Bits) : BitVec 64 :=
  if Binary64.isNaN (Binary64.fma x y z) then 0x7ff8000000000000#64 else Binary64.fma x y z

/-- The unpacked significand of a finite magnitude `M` (exponent and fraction fields). -/
def fmaUM (M : Nat) : Nat := if M / 2 ^ 52 = 0 then M % 2 ^ 52 else 2 ^ 52 + M % 2 ^ 52

/-- Its biased exponent, `1` for a subnormal or zero. -/
def fmaUE (M : Nat) : Nat := if M / 2 ^ 52 = 0 then 1 else M / 2 ^ 52

theorem fma_decode_fin (x : Binary64.Bits) (h1 : 0 < x.toNat % 2 ^ 63)
    (h2 : x.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    Binary64.decode x = .finite (Binary64.sign x) (fmaUM (x.toNat % 2 ^ 63))
      ((fmaUE (x.toNat % 2 ^ 63) : Int) - 1075) := by
  unfold fmaUM fmaUE
  by_cases h : x.toNat % 2 ^ 63 < 2 ^ 52
  · rw [Builtins.Float.decode64_sub x h1 h, ite_eq_left (by omega), ite_eq_left (by omega)]
    congr 1
    · omega
  · rw [Builtins.Float.decode64_normal x (by omega) h2, ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-! ## A rounding is never NaN -/

theorem fma_pack_mag (s : Bool) (mant : Nat) (q : Int) (h : mant < 2 ^ 53) :
    (Binary64.pack s mant q).toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
  have hsb : Binary64.signBit s = 0 ∨ Binary64.signBit s = 2 ^ 63 := by
    cases s <;> simp [Binary64.signBit]
  unfold Binary64.pack
  split
  · rw [BitVec.toNat_ofNat]; omega
  · simp only
    split
    · unfold Binary64.infBits; rw [BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_ofNat]; omega

theorem fma_roundMant_le (m : Nat) (e : Int) (hm : m ≠ 0) :
    roundMant m e (Binary64.quantum ((Nat.log2 m : Int) + e)) ≤ 2 ^ 53 := by
  obtain ⟨h1, h2⟩ := Binary64.log2_bounds hm
  generalize hL : Nat.log2 m = L at h1 h2
  have hq : (L : Int) + e - 52 ≤ Binary64.quantum ((L : Int) + e) := by
    unfold Binary64.quantum; omega
  generalize Binary64.quantum ((L : Int) + e) = q at hq
  unfold roundMant
  split
  · -- exact: `m·2^(e - q)`, `e - q ≤ 52 - L`
    have hj : (e - q).toNat + L ≤ 52 := by omega
    calc m * 2 ^ (e - q).toNat ≤ (2 ^ (L + 1) - 1) * 2 ^ (e - q).toNat :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ (L + 1) * 2 ^ (e - q).toNat := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (L + 1 + (e - q).toNat) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
  · have := Binary64.shiftRightRNE_le m (q - e).toNat
    have : m / 2 ^ (q - e).toNat < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    omega

theorem fma_rx_mag (s : Bool) (m : Nat) (e : Int) :
    (Binary64.roundExact s m e).toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
  rw [Binary64.roundExact_eq_roundMant]
  split
  · unfold Binary64.zeroBits; rw [BitVec.toNat_ofNat]
    cases s <;> simp [Binary64.signBit]
  · rename_i hm
    have hle := fma_roundMant_le m e hm
    split
    · exact fma_pack_mag _ _ _ (by decide)
    · exact fma_pack_mag _ _ _ (by omega)

theorem fma_not_nan_of_mag (x : Binary64.Bits) (h : x.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) :
    Binary64.isNaN x = false := by
  rcases Muldf3.decode_cases x with ⟨_, h'⟩ | ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, _, hd, _, _⟩
  · omega
  all_goals simp [Binary64.isNaN, hd]

theorem fma_rx_not_nan (s : Bool) (m : Nat) (e : Int) :
    Binary64.isNaN (Binary64.roundExact s m e) = false :=
  fma_not_nan_of_mag _ (fma_rx_mag s m e)

theorem fma_zeroBits_not_nan (s : Bool) : Binary64.isNaN (Binary64.zeroBits s) = false := by
  cases s <;> decide

theorem fmaModel_not_nan (sp sc : Bool) (P mc : Nat) (eP eC : Int) :
    Binary64.isNaN (fmaModel sp P eP sc mc eC) = false := by
  unfold fmaModel
  split
  · exact fma_rx_not_nan _ _ _
  · simp only
    split
    · exact fma_zeroBits_not_nan _
    · exact fma_rx_not_nan _ _ _

/-! ## Finite operands -/

/-- On finite operands (`x`, `y` nonzero, `z` finite or zero) `Binary64.fma` is `fmaModel`
of the unpacked fields. -/
theorem fma_model_fma (x y z : Binary64.Bits) (hx1 : 0 < x.toNat % 2 ^ 63)
    (hx2 : x.toNat % 2 ^ 63 < 0x7ff0000000000000) (hy1 : 0 < y.toNat % 2 ^ 63)
    (hy2 : y.toNat % 2 ^ 63 < 0x7ff0000000000000) (hz : z.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    Binary64.fma x y z =
      fmaModel (Binary64.sign x ^^ Binary64.sign y)
        (fmaUM (x.toNat % 2 ^ 63) * fmaUM (y.toNat % 2 ^ 63))
        ((fmaUE (x.toNat % 2 ^ 63) : Int) + fmaUE (y.toNat % 2 ^ 63) - 2150) (Binary64.sign z)
        (fmaUM (z.toNat % 2 ^ 63)) ((fmaUE (z.toNat % 2 ^ 63) : Int) - 1075) := by
  unfold Binary64.fma
  rw [fma_decode_fin x hx1 hx2, fma_decode_fin y hy1 hy2]
  simp only [mulValue]
  unfold fmaModel
  by_cases hz0 : z.toNat % 2 ^ 63 = 0
  · rw [Builtins.Float.decode64_zero z hz0, ite_eq_left (by unfold fmaUM; rw [hz0]; rfl)]
    simp only
    congr 1; omega
  · have hm : fmaUM (z.toNat % 2 ^ 63) ≠ 0 := by
      unfold fmaUM; split <;> omega
    rw [fma_decode_fin z (by omega) hz, ite_eq_right hm]
    simp only
    rw [show ((fmaUE (x.toNat % 2 ^ 63) : Int) - 1075 + ((fmaUE (y.toNat % 2 ^ 63) : Int) - 1075)) =
      (fmaUE (x.toNat % 2 ^ 63) : Int) + fmaUE (y.toNat % 2 ^ 63) - 2150 by omega]

theorem fma_sign_xor (a b : BitVec 64) :
    Binary64.sign (b ^^^ a) = (Binary64.sign a ^^ Binary64.sign b) := by
  rw [← Muldf3.testBit63, ← Muldf3.testBit63, ← Muldf3.testBit63, BitVec.toNat_xor,
    Nat.testBit_xor, Bool.xor_comm]

theorem fma_shr63 (x : BitVec 64) : (x >>> 63).toNat = if Binary64.sign x then 1 else 0 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  unfold Binary64.sign
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem fma_and_sign (x : BitVec 64) :
    (x &&& 0x8000000000000000#64).toNat = if Binary64.sign x then 2 ^ 63 else 0 := by
  rw [BitVec.toNat_and, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl,
    Muldf3.and_two_pow_eq, Muldf3.testBit63]

/-- The sign word of the bytecode (`e + 65 ..`, and the unpacking's): the product's sign
bit, and bit 0 set when `z`'s sign differs. -/
theorem fma_sg_eq (a b c : BitVec 64) :
    (b ^^^ a ^^^ c) >>> 63 ||| (b ^^^ a) &&& 0x8000000000000000#64 =
      fmaSgWord (Binary64.sign a ^^ Binary64.sign b) (Binary64.sign c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, fma_shr63, fma_and_sign, fma_sign_xor, fma_sign_xor]
  unfold fmaSgWord sgBits64
  generalize Binary64.sign a = sa
  generalize Binary64.sign b = sb
  generalize Binary64.sign c = sc
  cases sa <;> cases sb <;> cases sc <;> decide

/-- **Finite operands.** `fmaMain` of the unpacked fields is the result. -/
theorem fma_finite_eq (a b c ma mb mc D e : BitVec 64) (hx1 : 0 < a.toNat % 2 ^ 63)
    (hx2 : a.toNat % 2 ^ 63 < 0x7ff0000000000000) (hy1 : 0 < b.toNat % 2 ^ 63)
    (hy2 : b.toNat % 2 ^ 63 < 0x7ff0000000000000) (hz : c.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hma : ma.toNat = fmaUM (a.toNat % 2 ^ 63)) (hmb : mb.toNat = fmaUM (b.toNat % 2 ^ 63))
    (hmc : mc.toNat = fmaUM (c.toNat % 2 ^ 63))
    (hD : D.toInt = (fmaUE (a.toNat % 2 ^ 63) : Int) + fmaUE (b.toNat % 2 ^ 63) -
      fmaUE (c.toNat % 2 ^ 63))
    (he : e.toNat = fmaUE (c.toNat % 2 ^ 63)) :
    fmaMain ma mb mc D e (fmaSgWord (Binary64.sign a ^^ Binary64.sign b) (Binary64.sign c)) =
      fmaResult a b c := by
  have hu : ∀ M, M < 0x7ff0000000000000 → fmaUM M < 2 ^ 53 ∧ 1 ≤ fmaUE M ∧ fmaUE M ≤ 2046 ∧
      (fmaUM M < 2 ^ 52 → fmaUE M = 1) ∧ (0 < M → 1 ≤ fmaUM M) := by
    intro M hM
    unfold fmaUM fmaUE
    split <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := hu _ hx2
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hu _ hy2
  obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hu _ hz
  rw [fma_main_eq ma mb mc D e _ _ _ _ _ _ _ _ hma hmb hmc (ha5 hx1) ha1 (hb5 hy1) hb1 hc1
    ha2 ha3 hb2 hb3 hc2 hc3 ha4 hb4 hc4 hD he]
  unfold fmaResult
  rw [← fma_model_fma _ _ _ hx1 hx2 hy1 hy2 hz,
    ite_eq_right (by rw [fma_model_fma _ _ _ hx1 hx2 hy1 hy2 hz, fmaModel_not_nan]; decide)]

/-! ## The operands' fields -/

theorem fma_and_expmask (n : Nat) : n &&& 0x7ff0000000000000 = n / 2 ^ 52 % 2 ^ 11 * 2 ^ 52 := by
  rw [show (0x7ff0000000000000 : Nat) = (2 ^ 11 - 1) * 2 ^ 52 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 52 ≤ i
  · rw [Nat.sub_add_cancel h]; simp [h, Bool.and_comm]
  · simp [h]

theorem fma_and_2046 (n : Nat) : n &&& 2046 = n / 2 ^ 1 % 2 ^ 10 * 2 ^ 1 := by
  rw [show (2046 : Nat) = (2 ^ 10 - 1) * 2 ^ 1 from rfl]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : 1 ≤ i
  · rw [Nat.sub_add_cancel h]; simp [h, Bool.and_comm]
  · simp [h]

/-- The exponent field `(a >> 52) & 0x7ff`. -/
theorem fma_exp_toNat (a : BitVec 64) :
    (a >>> 52 &&& 0x7ff#64).toNat = a.toNat % 2 ^ 63 / 2 ^ 52 := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have := a.isLt
  omega

/-- The entry's factor `((a >> 52) + 1) & 0x7fe`: `0` exactly for an exponent field `0` or
`2047`, and below `2^11`. -/
theorem fma_t_toNat (a : BitVec 64) :
    ((a >>> 52) + 1#64 &&& 0x7fe#64).toNat < 2 ^ 11 ∧
    (((a >>> 52) + 1#64 &&& 0x7fe#64).toNat = 0 ↔
      (a.toNat % 2 ^ 63 / 2 ^ 52 = 0 ∨ a.toNat % 2 ^ 63 / 2 ^ 52 = 2047)) := by
  have ha := a.isLt
  have hs : ((a >>> 52) + 1#64).toNat = a.toNat / 2 ^ 52 + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [BitVec.toNat_and, hs, show (0x7fe#64).toNat = 2046 from rfl, fma_and_2046]
  constructor
  · omega
  · omega

/-- The unpacking's flag `((a & E) + E) >> 63`: `1` for a nonzero exponent field. -/
theorem fma_flag_toNat (a : BitVec 64) :
    (((a &&& 0x7ff0000000000000#64) + 0x7ff0000000000000#64) >>> 63).toNat =
      if a.toNat % 2 ^ 63 / 2 ^ 52 = 0 then 0 else 1 := by
  have ha := a.isLt
  have hm : (a &&& 0x7ff0000000000000#64).toNat = a.toNat % 2 ^ 63 / 2 ^ 52 * 2 ^ 52 := by
    rw [BitVec.toNat_and, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
      fma_and_expmask]
    omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hm]
  simp only [BitVec.toNat_ofNat]
  split <;> omega

/-- The unpacked significand `(t << 52) | (a & 0xfffffffffffff)`. -/
theorem fma_unpack_sig (a t : BitVec 64) (ht : t.toNat = if a.toNat % 2 ^ 63 / 2 ^ 52 = 0 then 0 else 1) :
    (t <<< 52 ||| a &&& 0xfffffffffffff#64).toNat = fmaUM (a.toNat % 2 ^ 63) := by
  have hf : (a &&& 0xfffffffffffff#64).toNat = a.toNat % 2 ^ 63 % 2 ^ 52 := by
    rw [Muldf3.toNat_sig]; omega
  have hf2 : a.toNat % 2 ^ 63 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_or, hf, BitVec.toNat_shiftLeft, ht, Nat.shiftLeft_eq]
  unfold fmaUM
  split
  · simp
  · rw [Nat.one_mul, Nat.mod_eq_of_lt (by decide), Nat.or_comm,
      Nat.or_two_pow_eq_add_of_lt hf2, Nat.add_comm]

/-- The unpacked exponent `(t ^ 1) | E`. -/
theorem fma_unpack_exp (a t : BitVec 64) (ht : t.toNat = if a.toNat % 2 ^ 63 / 2 ^ 52 = 0 then 0 else 1) :
    ((t ^^^ 1#64) ||| (a >>> 52 &&& 0x7ff#64)).toNat = fmaUE (a.toNat % 2 ^ 63) := by
  have hE := fma_exp_toNat a
  have hE2 : a.toNat % 2 ^ 63 / 2 ^ 52 < 2 ^ 11 := by have := a.isLt; omega
  unfold fmaUE
  split
  · rename_i h
    rw [ite_eq_left h] at ht
    have : t = 0#64 := BitVec.eq_of_toNat_eq ht
    subst this
    rw [BitVec.toNat_or, hE, h]; rfl
  · rename_i h
    rw [ite_eq_right h] at ht
    have : t = 1#64 := BitVec.eq_of_toNat_eq ht
    subst this
    rw [BitVec.toNat_or, hE]; simp

/-- A normal operand's significand with the implicit bit. -/
theorem fma_sig_normal (a : BitVec 64) (h1 : 1 ≤ a.toNat % 2 ^ 63 / 2 ^ 52) :
    (a &&& 0xfffffffffffff#64 ||| 0x10000000000000#64).toNat = fmaUM (a.toNat % 2 ^ 63) := by
  have hf : (a &&& 0xfffffffffffff#64).toNat = a.toNat % 2 ^ 63 % 2 ^ 52 := by
    rw [Muldf3.toNat_sig]; omega
  have hf2 : a.toNat % 2 ^ 63 % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_or, hf, show (0x10000000000000#64).toNat = 2 ^ 52 from rfl,
    Nat.or_two_pow_eq_add_of_lt hf2]
  unfold fmaUM
  rw [ite_eq_right (by omega)]
  omega

/-! ## The special operands -/

theorem fma_nan_result {x y z : Binary64.Bits} (h : Binary64.fma x y z = Binary64.nanBits) :
    fmaResult x y z = 0x7ff8000000000000#64 := by
  unfold fmaResult; rw [h]; rfl

/-- The result where the model gives a non-NaN pattern `r`. -/
theorem fma_result_of {x y z r : Binary64.Bits} (h : Binary64.fma x y z = r)
    (hr : Binary64.isNaN r = false) : fmaResult x y z = r := by
  unfold fmaResult; rw [h, hr]; rfl

theorem fma_inf_bits (s : Bool) :
    sgBits64 s ||| 0x7ff0000000000000#64 = Binary64.infBits s := by
  cases s <;> decide

theorem fma_infBits_not_nan (s : Bool) : Binary64.isNaN (Binary64.infBits s) = false := by
  cases s <;> decide

theorem fma_zero_bits (a b c : BitVec 64) :
    (c &&& 0x8000000000000000#64) &&& (b ^^^ a) =
      Binary64.zeroBits ((Binary64.sign a ^^ Binary64.sign b) && Binary64.sign c) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (c &&& 0x8000000000000000#64) &&& (b ^^^ a) =
      (c &&& 0x8000000000000000#64) &&& ((b ^^^ a) &&& 0x8000000000000000#64) := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_and]
    cases c[i] <;> cases (b ^^^ a)[i] <;> simp
  rw [h1, BitVec.toNat_and, fma_and_sign, fma_and_sign, fma_sign_xor]
  unfold Binary64.zeroBits
  generalize Binary64.sign a = sa
  generalize Binary64.sign b = sb
  generalize Binary64.sign c = sc
  cases sa <;> cases sb <;> cases sc <;> decide

theorem fma_sp_bits (a b : BitVec 64) :
    (b ^^^ a) &&& 0x8000000000000000#64 = sgBits64 (Binary64.sign a ^^ Binary64.sign b) := by
  apply BitVec.eq_of_toNat_eq
  rw [fma_and_sign, fma_sign_xor, sgBits64_toNat]
  generalize (Binary64.sign a ^^ Binary64.sign b) = s
  cases s <;> rfl

/-- A non-NaN operand decodes to a zero, a finite value or an infinity of its sign. -/
theorem fma_decode_cls (x : Binary64.Bits) (h : x.toNat % 2 ^ 63 ≤ 0x7ff0000000000000) :
    (x.toNat % 2 ^ 63 = 0 ∧ Binary64.decode x = .zero (Binary64.sign x)) ∨
    (0 < x.toNat % 2 ^ 63 ∧ x.toNat % 2 ^ 63 < 0x7ff0000000000000 ∧
      ∃ m e, Binary64.decode x = .finite (Binary64.sign x) m e) ∨
    (x.toNat % 2 ^ 63 = 0x7ff0000000000000 ∧ Binary64.decode x = .inf (Binary64.sign x)) := by
  by_cases h0 : x.toNat % 2 ^ 63 = 0
  · exact Or.inl ⟨h0, Builtins.Float.decode64_zero x h0⟩
  · by_cases hi : x.toNat % 2 ^ 63 = 0x7ff0000000000000
    · exact Or.inr (Or.inr ⟨hi, Builtins.Float.decode64_inf x hi⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, _, _, fma_decode_fin x (by omega) (by omega)⟩)

/-- The unpacked exponent `(t ^ 1) | E` as a signed value. -/
theorem fma_unpack_exp_toInt (a : BitVec 64) (h : a.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    (((((a &&& 0x7ff0000000000000#64) + 0x7ff0000000000000#64) >>> 63 ^^^ 1#64) |||
        a >>> 52 &&& 0x7ff#64)).toInt = fmaUE (a.toNat % 2 ^ 63) ∧
      fmaUE (a.toNat % 2 ^ 63) ≤ 2046 := by
  have hu := fma_unpack_exp a _ (fma_flag_toNat a)
  have hb : fmaUE (a.toNat % 2 ^ 63) ≤ 2046 := by unfold fmaUE; split <;> omega
  refine ⟨?_, hb⟩
  rw [BitVec.toInt_eq_toNat_cond, hu]
  split <;> omega

/-- The unpacking's `D = ea - ec + eb`, signed. -/
theorem fma_cold_D (a b c : BitVec 64) (ha : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 < 0x7ff0000000000000) (hc : c.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    ((((a &&& 0x7ff0000000000000#64) + 0x7ff0000000000000#64) >>> 63 ^^^ 1#64 |||
        a >>> 52 &&& 0x7ff#64) -
      ((((c &&& 0x7ff0000000000000#64) + 0x7ff0000000000000#64) >>> 63 ^^^ 1#64) |||
        c >>> 52 &&& 0x7ff#64) +
      (((b &&& 0x7ff0000000000000#64) + 0x7ff0000000000000#64) >>> 63 ^^^ 1#64 |||
        b >>> 52 &&& 0x7ff#64)).toInt =
      (fmaUE (a.toNat % 2 ^ 63) : Int) + fmaUE (b.toNat % 2 ^ 63) - fmaUE (c.toNat % 2 ^ 63) := by
  obtain ⟨ta, hua⟩ := fma_unpack_exp_toInt a ha
  obtain ⟨tb, hub⟩ := fma_unpack_exp_toInt b hb
  obtain ⟨tc, huc⟩ := fma_unpack_exp_toInt c hc
  rw [Muldf3.toInt_add_eq (Muldf3.toInt_sub_eq ta tc (by omega) (by omega) (by omega) (by omega) rfl)
    tb (by omega) (by omega) (by omega) (by omega) rfl]
  omega

/-- The special-operand block computes the result, for every input. -/
theorem fma_cold_eq (a b c : BitVec 64) :
    fmaCold a b c (a >>> 52 &&& 0x7ff#64) (b >>> 52 &&& 0x7ff#64) (c >>> 52 &&& 0x7ff#64) =
      fmaResult a b c := by
  have hA := Muldf3.toNat_abs a
  have hB := Muldf3.toNat_abs b
  have hC := Muldf3.toNat_abs c
  have hMa : a.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hMb : b.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hMc : c.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  unfold fmaCold fmaUnpack
  simp only []
  rw [fma_sp_bits]
  generalize hsx : Binary64.sign a = sx
  generalize hsy : Binary64.sign b = sy
  generalize hsz : Binary64.sign c = sz
  have hscb : c &&& 0x8000000000000000#64 = sgBits64 sz := by
    apply BitVec.eq_of_toNat_eq; rw [fma_and_sign, hsz, sgBits64_toNat]; cases sz <;> rfl
  rw [hscb]
  -- NaN operands
  by_cases nx : 0x7ff0000000000000#64 < a &&& 0x7fffffffffffffff#64
  · rw [ite_eq_left nx]
    have : 0x7ff0000000000000 < a.toNat % 2 ^ 63 := by rw [BitVec.lt_def, hA] at nx; exact nx
    exact (fma_nan_result (by unfold Binary64.fma; rw [Builtins.Float.decode64_nan a this]; rfl)).symm
  rw [ite_eq_right nx]
  have nx' : a.toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
    rw [BitVec.lt_def, hA, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at nx
    omega
  by_cases ny : 0x7ff0000000000000#64 < b &&& 0x7fffffffffffffff#64
  · rw [ite_eq_left ny]
    have : 0x7ff0000000000000 < b.toNat % 2 ^ 63 := by rw [BitVec.lt_def, hB] at ny; exact ny
    refine (fma_nan_result ?_).symm
    unfold Binary64.fma; rw [Builtins.Float.decode64_nan b this]
    cases Binary64.decode a <;> rfl
  rw [ite_eq_right ny]
  have ny' : b.toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
    rw [BitVec.lt_def, hB, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at ny
    omega
  by_cases nz : 0x7ff0000000000000#64 < c &&& 0x7fffffffffffffff#64
  · rw [ite_eq_left nz]
    have : 0x7ff0000000000000 < c.toNat % 2 ^ 63 := by rw [BitVec.lt_def, hC] at nz; exact nz
    refine (fma_nan_result ?_).symm
    unfold Binary64.fma; rw [Builtins.Float.decode64_nan c this]
    generalize mulValue (Binary64.decode a) (Binary64.decode b) = v
    cases v <;> rfl
  rw [ite_eq_right nz]
  have nz' : c.toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
    rw [BitVec.lt_def, hC, show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at nz
    omega
  have hia : (a &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) ↔
      a.toNat % 2 ^ 63 = 0x7ff0000000000000 := by
    rw [← hA]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hib : (b &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) ↔
      b.toNat % 2 ^ 63 = 0x7ff0000000000000 := by
    rw [← hB]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hic : (c &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) ↔
      c.toNat % 2 ^ 63 = 0x7ff0000000000000 := by
    rw [← hC]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hza : (a &&& 0x7fffffffffffffff#64 = 0#64) ↔ a.toNat % 2 ^ 63 = 0 := by
    rw [← hA]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hzb : (b &&& 0x7fffffffffffffff#64 = 0#64) ↔ b.toNat % 2 ^ 63 = 0 := by
    rw [← hB]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have hzc : (c &&& 0x7fffffffffffffff#64 = 0#64) ↔ c.toNat % 2 ^ 63 = 0 := by
    rw [← hC]; constructor
    · intro h; rw [h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl
  have dx := fma_decode_cls a nx'
  have dy := fma_decode_cls b ny'
  have dz := fma_decode_cls c nz'
  rw [hsx] at dx
  rw [hsy] at dy
  rw [hsz] at dz
  have hsg : ∀ s t : Bool, sgBits64 s ≠ sgBits64 t ↔ s ≠ t := by
    intro s t; cases s <;> cases t <;> decide
  -- an infinite `x`
  by_cases ia : a.toNat % 2 ^ 63 = 0x7ff0000000000000
  · rw [ite_eq_left (hia.2 ia)]
    have hdx : Binary64.decode a = .inf sx := by
      rcases dx with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
    by_cases zb : b.toNat % 2 ^ 63 = 0
    · rw [ite_eq_left (hzb.2 zb)]
      have hdy : Binary64.decode b = .zero sy := by
        rcases dy with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> first | omega | exact h
      exact (fma_nan_result (by unfold Binary64.fma; rw [hdx, hdy]; rfl)).symm
    rw [ite_eq_right (fun h => zb (hzb.1 h))]
    have hp : mulValue (Binary64.decode a) (Binary64.decode b) = .inf (sx ^^ sy) := by
      rw [hdx]
      rcases dy with ⟨h, -⟩ | ⟨-, -, m, e, h⟩ | ⟨-, h⟩
      · omega
      · rw [h]; rfl
      · rw [h]; rfl
    by_cases ic : c.toNat % 2 ^ 63 = 0x7ff0000000000000
    · have hdz : Binary64.decode c = .inf sz := by
        rcases dz with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
      rw [ite_eq_right (fun h => h (hic.2 ic))]
      by_cases hs : sgBits64 (sx ^^ sy) ≠ sgBits64 sz
      · rw [ite_eq_left hs]
        refine (fma_nan_result ?_).symm
        unfold Binary64.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_right ((hsg _ _).1 hs)]
      · rw [ite_eq_right hs, fma_inf_bits]
        have hs' : (sx ^^ sy) = sz := Classical.byContradiction fun h' => hs ((hsg _ _).2 h')
        refine (fma_result_of ?_ (fma_infBits_not_nan _)).symm
        unfold Binary64.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_left hs']
    · rw [ite_eq_left (fun h => ic (hic.1 h)), fma_inf_bits]
      refine (fma_result_of ?_ (fma_infBits_not_nan _)).symm
      unfold Binary64.fma; rw [hp]
      rcases dz with ⟨-, h⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h]
      · omega
  rw [ite_eq_right (fun h => ia (hia.1 h))]
  -- an infinite `y` (`x` zero or finite)
  by_cases ib : b.toNat % 2 ^ 63 = 0x7ff0000000000000
  · rw [ite_eq_left (hib.2 ib)]
    have hdy : Binary64.decode b = .inf sy := by
      rcases dy with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
    by_cases za : a.toNat % 2 ^ 63 = 0
    · rw [ite_eq_left (hza.2 za)]
      have hdx : Binary64.decode a = .zero sx := by
        rcases dx with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> first | omega | exact h
      exact (fma_nan_result (by unfold Binary64.fma; rw [hdx, hdy]; rfl)).symm
    rw [ite_eq_right (fun h => za (hza.1 h))]
    have hp : mulValue (Binary64.decode a) (Binary64.decode b) = .inf (sx ^^ sy) := by
      rw [hdy]
      rcases dx with ⟨h, -⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · omega
      · rw [h]; rfl
      · omega
    by_cases ic : c.toNat % 2 ^ 63 = 0x7ff0000000000000
    · have hdz : Binary64.decode c = .inf sz := by
        rcases dz with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
      rw [ite_eq_right (fun h => h (hic.2 ic))]
      by_cases hs : sgBits64 (sx ^^ sy) ≠ sgBits64 sz
      · rw [ite_eq_left hs]
        refine (fma_nan_result ?_).symm
        unfold Binary64.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_right ((hsg _ _).1 hs)]
      · rw [ite_eq_right hs, fma_inf_bits]
        have hs' : (sx ^^ sy) = sz := Classical.byContradiction fun h' => hs ((hsg _ _).2 h')
        refine (fma_result_of ?_ (fma_infBits_not_nan _)).symm
        unfold Binary64.fma; rw [hp, hdz]
        simp only
        rw [ite_eq_left hs']
    · rw [ite_eq_left (fun h => ic (hic.1 h)), fma_inf_bits]
      refine (fma_result_of ?_ (fma_infBits_not_nan _)).symm
      unfold Binary64.fma; rw [hp]
      rcases dz with ⟨-, h⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h]
      · omega
  rw [ite_eq_right (fun h => ib (hib.1 h))]
  -- the product is zero or finite
  have hpz : a.toNat % 2 ^ 63 = 0 ∨ b.toNat % 2 ^ 63 = 0 →
      mulValue (Binary64.decode a) (Binary64.decode b) = .zero (sx ^^ sy) := by
    intro h0
    rcases dx with ⟨hx0, hx'⟩ | ⟨hx0, -, m, e, hx'⟩ | ⟨h, -⟩ <;>
      rcases dy with ⟨hy0, hy'⟩ | ⟨hy0, -, m', e', hy'⟩ | ⟨h', -⟩ <;>
      first | omega | (rw [hx', hy']; rfl)
  -- an infinite `z`
  by_cases ic : c.toNat % 2 ^ 63 = 0x7ff0000000000000
  · rw [ite_eq_left (hic.2 ic)]
    have hdz : Binary64.decode c = .inf sz := by
      rcases dz with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ <;> first | omega | exact h
    refine (fma_result_of ?_ (fma_not_nan_of_mag c (by omega))).symm
    unfold Binary64.fma
    rw [hdz]
    by_cases h0 : a.toNat % 2 ^ 63 = 0 ∨ b.toNat % 2 ^ 63 = 0
    · rw [hpz h0]
    · rcases dx with ⟨h, -⟩ | ⟨-, -, m, e, hx'⟩ | ⟨h, -⟩ <;>
        rcases dy with ⟨h', -⟩ | ⟨-, -, m', e', hy'⟩ | ⟨h', -⟩ <;>
        first | omega | (rw [hx', hy']; rfl)
  rw [ite_eq_right (fun h => ic (hic.1 h))]
  -- a zero product
  by_cases h0 : a &&& 0x7fffffffffffffff#64 = 0#64 ∨ b &&& 0x7fffffffffffffff#64 = 0#64
  · rw [ite_eq_left h0]
    have h0' : a.toNat % 2 ^ 63 = 0 ∨ b.toNat % 2 ^ 63 = 0 := by
      rcases h0 with h | h
      · exact Or.inl (hza.1 h)
      · exact Or.inr (hzb.1 h)
    by_cases zc : c &&& 0x7fffffffffffffff#64 = 0#64
    · rw [ite_eq_left zc, ← hscb, fma_zero_bits, hsx, hsy, hsz]
      have zc' := hzc.1 zc
      have hdz : Binary64.decode c = .zero sz := by
        rcases dz with ⟨-, h⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> first | omega | exact h
      refine (fma_result_of ?_ (fma_zeroBits_not_nan _)).symm
      unfold Binary64.fma; rw [hpz h0', hdz]
    · rw [ite_eq_right zc]
      have hzc' : c.toNat % 2 ^ 63 ≠ 0 := fun h => zc (hzc.2 h)
      refine (fma_result_of ?_ (fma_not_nan_of_mag c (by omega))).symm
      unfold Binary64.fma; rw [hpz h0']
      rcases dz with ⟨h, -⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · omega
      · rw [h]
      · omega
  rw [ite_eq_right h0]
  -- finite operands: the unpacking
  have hxa : 0 < a.toNat % 2 ^ 63 := by
    have : ¬ a.toNat % 2 ^ 63 = 0 := fun h => h0 (Or.inl (hza.2 h)); omega
  have hyb : 0 < b.toNat % 2 ^ 63 := by
    have : ¬ b.toNat % 2 ^ 63 = 0 := fun h => h0 (Or.inr (hzb.2 h)); omega
  have hfa := fma_flag_toNat a
  have hfb := fma_flag_toNat b
  have hfc := fma_flag_toNat c
  have hUEa := fma_unpack_exp a _ hfa
  have hUEb := fma_unpack_exp b _ hfb
  have hUEc := fma_unpack_exp c _ hfc
  have hUa : ∀ M, M < 0x7ff0000000000000 → fmaUE M ≤ 2046 := by
    intro M hM; unfold fmaUE; split <;> omega
  have hD := fma_cold_D a b c (by omega) (by omega) (by omega)
  have hsgw := fma_sg_eq a b c
  rw [hsx, hsy, hsz] at hsgw
  have e1 := fma_finite_eq a b c _ _ _ _ _ hxa (by omega) hyb (by omega) (by omega)
    (fma_unpack_sig a _ hfa) (fma_unpack_sig b _ hfb) (fma_unpack_sig c _ hfc) hD hUEc
  rw [hsx, hsy, hsz] at e1
  rw [← e1, ← hsgw, fma_sp_bits, hsx, hsy]

/-! ## The entry -/

/-- **Layer 2.** The transcription is the model's result. -/
theorem fmaImpl_eq (a b c : BitVec 64) : fmaImpl a b c = fmaResult a b c := by
  have hcold := fma_cold_eq a b c
  obtain ⟨ta1, ta2⟩ := fma_t_toNat a
  obtain ⟨tb1, tb2⟩ := fma_t_toNat b
  obtain ⟨tc1, tc2⟩ := fma_t_toNat c
  unfold fmaImpl
  simp only []
  split
  · exact hcold
  rename_i h
  -- the product of the factors is nonzero: every exponent field is normal
  have hprod : ((b >>> 52) + 1#64 &&& 0x7fe#64) * ((a >>> 52) + 1#64 &&& 0x7fe#64) *
      ((c >>> 52) + 1#64 &&& 0x7fe#64) = BitVec.ofNat 64
        (((b >>> 52) + 1#64 &&& 0x7fe#64).toNat * ((a >>> 52) + 1#64 &&& 0x7fe#64).toNat *
          ((c >>> 52) + 1#64 &&& 0x7fe#64).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    generalize ((b >>> 52) + 1#64 &&& 0x7fe#64).toNat = x at tb1 ⊢
    generalize ((a >>> 52) + 1#64 &&& 0x7fe#64).toNat = y at ta1 ⊢
    generalize ((c >>> 52) + 1#64 &&& 0x7fe#64).toNat = z at tc1 ⊢
    have hxy : x * y < 2 ^ 22 := by
      calc x * y < 2 ^ 11 * 2 ^ 11 := Nat.mul_lt_mul_of_lt_of_lt tb1 ta1
        _ = 2 ^ 22 := by rw [← Nat.pow_add]
    have hxyz : x * y * z < 2 ^ 33 := by
      calc x * y * z < 2 ^ 22 * 2 ^ 11 := Nat.mul_lt_mul_of_lt_of_lt hxy tc1
        _ = 2 ^ 33 := by rw [← Nat.pow_add]
    have h1 : x * y % 2 ^ 64 = x * y := Nat.mod_eq_of_lt (by omega)
    have h2 : x * y * z % 2 ^ 64 = x * y * z := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
  rw [hprod] at h
  have hne : ((b >>> 52) + 1#64 &&& 0x7fe#64).toNat * ((a >>> 52) + 1#64 &&& 0x7fe#64).toNat *
      ((c >>> 52) + 1#64 &&& 0x7fe#64).toNat ≠ 0 := by
    intro h'; apply h; rw [h']
  have na : ((a >>> 52) + 1#64 &&& 0x7fe#64).toNat ≠ 0 := fun h' => hne (by rw [h']; simp)
  have nb : ((b >>> 52) + 1#64 &&& 0x7fe#64).toNat ≠ 0 := fun h' => hne (by rw [h']; simp)
  have nc : ((c >>> 52) + 1#64 &&& 0x7fe#64).toNat ≠ 0 := fun h' => hne (by rw [h']; simp)
  have ea1 : 1 ≤ a.toNat % 2 ^ 63 / 2 ^ 52 ∧ a.toNat % 2 ^ 63 / 2 ^ 52 ≤ 2046 := by
    have := (not_congr ta2).mp na; have := a.isLt; omega
  have eb1 : 1 ≤ b.toNat % 2 ^ 63 / 2 ^ 52 ∧ b.toNat % 2 ^ 63 / 2 ^ 52 ≤ 2046 := by
    have := (not_congr tb2).mp nb; have := b.isLt; omega
  have ec1 : 1 ≤ c.toNat % 2 ^ 63 / 2 ^ 52 ∧ c.toNat % 2 ^ 63 / 2 ^ 52 ≤ 2046 := by
    have := (not_congr tc2).mp nc; have := c.isLt; omega
  have hEa := fma_exp_toNat a
  have hEb := fma_exp_toNat b
  have hEc := fma_exp_toNat c
  have hUE : ∀ x : BitVec 64, 1 ≤ x.toNat % 2 ^ 63 / 2 ^ 52 →
      fmaUE (x.toNat % 2 ^ 63) = x.toNat % 2 ^ 63 / 2 ^ 52 := by
    intro x hx; unfold fmaUE; rw [ite_eq_right (by omega)]
  have hD : ((b >>> 52 &&& 0x7ff#64) + (a >>> 52 &&& 0x7ff#64) - (c >>> 52 &&& 0x7ff#64)).toInt =
      (fmaUE (a.toNat % 2 ^ 63) : Int) + fmaUE (b.toNat % 2 ^ 63) - fmaUE (c.toNat % 2 ^ 63) := by
    rw [hUE a ea1.1, hUE b eb1.1, hUE c ec1.1]
    have t : ∀ x : BitVec 64, (x >>> 52 &&& 0x7ff#64).toInt = (x.toNat % 2 ^ 63 / 2 ^ 52 : Nat) := by
      intro x
      rw [BitVec.toInt_eq_toNat_cond, fma_exp_toNat]
      have := x.isLt
      split <;> omega
    rw [Muldf3.toInt_sub_eq (Muldf3.toInt_add_eq (t b) (t a) (by omega) (by omega) (by omega)
      (by omega) rfl) (t c) (by omega) (by omega) (by omega) (by omega) rfl]
    omega
  rw [fma_sg_eq]
  exact fma_finite_eq a b c _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    (fma_sig_normal a ea1.1) (fma_sig_normal b eb1.1) (fma_sig_normal c ec1.1) hD
    (by rw [hEc, hUE c ec1.1])

/-- **Layer 2**, as the spec's post: the result agrees with `Binary64.fma` (any quiet NaN for
a NaN: the bytecode returns `0x7ff8000000000000`). -/
theorem fmaImpl_agrees (a b c : BitVec 64) :
    Binary64.AgreesQNaN (Binary64.fma a b c) (fmaImpl a b c) := by
  rw [fmaImpl_eq]
  unfold fmaResult Binary64.AgreesQNaN
  split
  · decide
  · rfl

end Builtins.Float.Fma
