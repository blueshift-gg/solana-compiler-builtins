import Builtins.Float.Fma.Main
import Builtins.Float.Truncdfsf2Math
import Builtins.Float.Muldf3.Bits
import Ieee754.Binary64.Fma
import Ieee754.Binary64.MinMax

/-!
# `fma`, layer 2: the transcription is the model

`fmaImpl_eq`: `fmaImpl a b c` (`Builtins/Float/Fma/Impl.lean`) is `fmaResult a b c`:
`Binary64.fma`, or where it is NaN a quiet NaN: `z` itself for a quiet NaN `z` and finite
factors (`fmaKeep`), else `0x7ff8000000000000`. `fmaImpl_agrees` restates it as the spec's
post.

* `fma_finite_eq`: finite operands (`x`, `y` nonzero, `z` finite or zero), through either
  path to `fmaMain` (the normal operands' significands, or the special-operand block's
  unpacking): the model's `fmaModel` (`fma_main_eq`, `Builtins/Float/Fma/Main.lean`), which
  is `Binary64.fma` there (`fma_model_fma`) and never NaN;
* the special operands, case by case against `Binary64.fma`'s special cases (`fma_cold_eq`):
  an infinite or NaN factor (`fma_inf_eq`), finite factors and an infinite or NaN `z`
  (`fma_zspec_eq`), a zero factor, `z = ±0` (`fma_z0_eq`: the product alone, the model's
  rounding of `x·y`) and the unpacking of a nonzero `z` (`fma_fin_eq`);
* the entry's test: a product of `(E + 1) & 0x7fe` over the three exponent fields `E`,
  zero exactly when one of them is `0` or `2047` (`fma_t_toNat`).
-/

namespace Builtins.Float.Fma

open Ieee754
open Ieee754.Binary64 (signed mulValue roundMant)

-- `omega` certificates with 64-bit constants nest deeply.
set_option maxRecDepth 10000

/-- Where the bytecode keeps `z` for a NaN result: finite factors and a quiet NaN `z`. -/
def fmaKeep (x y z : Binary64.Bits) : Prop :=
  x.toNat % 2 ^ 63 < 0x7ff0000000000000 ∧ y.toNat % 2 ^ 63 < 0x7ff0000000000000 ∧
    0x7ff8000000000000 ≤ z.toNat % 2 ^ 63

instance (x y z : Binary64.Bits) : Decidable (fmaKeep x y z) := by
  unfold fmaKeep; infer_instance

/-- What the bytecode returns: `Binary64.fma`, or for a NaN `z` itself where it is a quiet NaN
and the factors are finite (`fmaKeep`), else `0x7ff8000000000000`. -/
def fmaResult (x y z : Binary64.Bits) : BitVec 64 :=
  if Binary64.isNaN (Binary64.fma x y z) then
    (if fmaKeep x y z then z else 0x7ff8000000000000#64)
  else Binary64.fma x y z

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

theorem fma_nan_result {x y z : Binary64.Bits} (h : Binary64.fma x y z = Binary64.nanBits)
    (hk : ¬ fmaKeep x y z) : fmaResult x y z = 0x7ff8000000000000#64 := by
  unfold fmaResult; rw [h, ite_eq_left (by decide), ite_eq_right hk]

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
    (b ^^^ a) &&& 0x8000000000000000#64 &&& c =
      Binary64.zeroBits ((Binary64.sign a ^^ Binary64.sign b) && Binary64.sign c) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (b ^^^ a) &&& 0x8000000000000000#64 &&& c =
      ((b ^^^ a) &&& 0x8000000000000000#64) &&& (c &&& 0x8000000000000000#64) := by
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
theorem fma_unpack_exp_toInt (a t : BitVec 64) (h : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (ht : t.toNat = if a.toNat % 2 ^ 63 / 2 ^ 52 = 0 then 0 else 1) :
    ((t ^^^ 1#64) ||| a >>> 52 &&& 0x7ff#64).toInt = fmaUE (a.toNat % 2 ^ 63) ∧
      fmaUE (a.toNat % 2 ^ 63) ≤ 2046 := by
  have hu := fma_unpack_exp a _ ht
  have hb : fmaUE (a.toNat % 2 ^ 63) ≤ 2046 := by unfold fmaUE; split <;> omega
  refine ⟨?_, hb⟩
  rw [BitVec.toInt_eq_toNat_cond, hu]
  split <;> omega

/-- The flag `(|a| + E) >> 63` of the factors' unpacking: `1` for a nonzero exponent field. -/
theorem fma_flag_abs_toNat (a : BitVec 64) :
    (((a &&& 0x7fffffffffffffff#64) + 0x7ff0000000000000#64) >>> 63).toNat =
      if a.toNat % 2 ^ 63 / 2 ^ 52 = 0 then 0 else 1 := by
  have ha := Muldf3.toNat_abs a
  have hm : a.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, ha]
  simp only [BitVec.toNat_ofNat]
  split <;> omega

/-- `|a|`'s fraction is `a`'s. -/
theorem fma_abs_frac (a : BitVec 64) :
    a &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64 = a &&& 0xfffffffffffff#64 := by
  rw [BitVec.and_assoc]; rfl

/-- `x << 42 >> 32` keeps the low 22 bits of `x`, which `ma` and `|a|` share. -/
theorem fma_lo22 (x y : BitVec 64) (h : x.toNat % 2 ^ 22 = y.toNat % 2 ^ 22) :
    x <<< 42 >>> 32 = y <<< 42 >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have hx : x.toNat * 2 ^ 42 % 2 ^ 64 = x.toNat % 2 ^ 22 * 2 ^ 42 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 22 * 2 ^ 42 by decide, Nat.mul_mod_mul_right]
  have hy : y.toNat * 2 ^ 42 % 2 ^ 64 = y.toNat % 2 ^ 22 * 2 ^ 42 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 22 * 2 ^ 42 by decide, Nat.mul_mod_mul_right]
  rw [hx, hy, h]

/-- `x << 41 >> 32` keeps the low 23 bits of `x`. -/
theorem fma_lo23 (x y : BitVec 64) (h : x.toNat % 2 ^ 23 = y.toNat % 2 ^ 23) :
    x <<< 41 >>> 32 = y <<< 41 >>> 32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  have hx : x.toNat * 2 ^ 41 % 2 ^ 64 = x.toNat % 2 ^ 23 * 2 ^ 41 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 23 * 2 ^ 41 by decide, Nat.mul_mod_mul_right]
  have hy : y.toNat * 2 ^ 41 % 2 ^ 64 = y.toNat % 2 ^ 23 * 2 ^ 41 := by
    rw [show (2 : Nat) ^ 64 = 2 ^ 23 * 2 ^ 41 by decide, Nat.mul_mod_mul_right]
  rw [hx, hy, h]

/-- The unpacked factor `(t << 52) | (|a| & F)` and `|a|` share their low 52 bits. -/
theorem fma_unpack_lo (a t : BitVec 64) (k : Nat) (hk : k ≤ 52) :
    (t <<< 52 ||| a &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64).toNat % 2 ^ k =
      (a &&& 0x7fffffffffffffff#64).toNat % 2 ^ k := by
  rw [fma_abs_frac, BitVec.toNat_or, Muldf3.toNat_sig, Muldf3.toNat_abs, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have h1 : (t.toNat * 2 ^ 52 % 2 ^ 64) % 2 ^ k = 0 := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k ≤ 64))]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hk) _)
  rw [Nat.or_mod_two_pow, h1, Nat.zero_or, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k ≤ 63))]

/-- `D = (eb + ea) - ec` of the unpacking of `z`, signed. -/
theorem fma_cold_D (ea eb ec : BitVec 64) (A B C : Nat) (ha : ea.toInt = A) (hb : eb.toInt = B)
    (hc : ec.toInt = C) (hA : A ≤ 2046) (hB : B ≤ 2046) (hC : C ≤ 2046) :
    (eb + ea - ec).toInt = (A : Int) + B - C := by
  rw [Muldf3.toInt_sub_eq (Muldf3.toInt_add_eq hb ha (by omega) (by omega) (by omega) (by omega)
    rfl) hc (by omega) (by omega) (by omega) (by omega) rfl]
  omega

/-- `x << 1` is above the shifted infinity exactly for a NaN. -/
theorem fma_shl1_nan (a : BitVec 64) :
    (0xffe0000000000000#64 < a <<< 1) ↔ 0x7ff0000000000000 < a.toNat % 2 ^ 63 := by
  rw [BitVec.lt_def, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  simp only [BitVec.toNat_ofNat]
  have := a.isLt
  omega

/-- The exponent field is `2047` exactly for an infinity or a NaN. -/
theorem fma_exp_max (a : BitVec 64) :
    (a >>> 52 &&& 0x7ff#64 = 0x7ff#64) ↔ 0x7ff0000000000000 ≤ a.toNat % 2 ^ 63 := by
  have hE := fma_exp_toNat a
  have hm : a.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  constructor
  · intro h; rw [h] at hE; simp only [BitVec.toNat_ofNat] at hE; omega
  · intro h; apply BitVec.eq_of_toNat_eq; rw [hE]; simp only [BitVec.toNat_ofNat]; omega

/-- The sign test of the bytecode (`r s< 0`). -/
theorem fma_slt_zero (x : BitVec 64) : x.slt 0#64 = Binary64.sign x := by
  unfold Binary64.sign
  rw [BitVec.slt, show (0#64).toInt = 0 from rfl, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split
  · rename_i h; simp only [decide_eq_decide]; omega
  · rename_i h; simp only [decide_eq_decide]; omega

/-- `|x| ^ |y|` as the bytecode tests it. -/
theorem fma_xor_abs (a b : BitVec 64) :
    ((b ^^^ a) &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) ↔
      (b.toNat % 2 ^ 63) ^^^ (a.toNat % 2 ^ 63) = 0x7ff0000000000000 := by
  have h : ((b ^^^ a) &&& 0x7fffffffffffffff#64).toNat =
      (b.toNat % 2 ^ 63) ^^^ (a.toNat % 2 ^ 63) := by
    rw [Muldf3.toNat_abs, BitVec.toNat_xor, Nat.xor_mod_two_pow]
  constructor
  · intro h'; rw [← h, h']; rfl
  · intro h'; apply BitVec.eq_of_toNat_eq; rw [h, h']; rfl

theorem fma_xor_inf (B : Nat) : B ^^^ 0x7ff0000000000000 = 0x7ff0000000000000 ↔ B = 0 := by
  constructor
  · intro h
    have := congrArg (· ^^^ 0x7ff0000000000000) h
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at this
    exact this
  · intro h; subst h; rfl

/-- **An infinite or NaN factor.** -/
theorem fma_inf_eq (a b c : BitVec 64)
    (hab : 0x7ff0000000000000 ≤ a.toNat % 2 ^ 63 ∨ 0x7ff0000000000000 ≤ b.toNat % 2 ^ 63) :
    fmaInf a b c (c >>> 52 &&& 0x7ff#64) = fmaResult a b c := by
  have hk : ¬ fmaKeep a b c := by unfold fmaKeep; omega
  have hMa : a.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hMb : b.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hMc : c.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  unfold fmaInf
  -- NaN factors
  by_cases nx : 0xffe0000000000000#64 < a <<< 1
  · rw [ite_eq_left nx]
    have := (fma_shl1_nan a).1 nx
    exact (fma_nan_result (by unfold Binary64.fma; rw [Builtins.Float.decode64_nan a this]; rfl)
      hk).symm
  rw [ite_eq_right nx]
  have nx' : a.toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
    have := (not_congr (fma_shl1_nan a)).1 nx; omega
  by_cases ny : 0xffe0000000000000#64 < b <<< 1
  · rw [ite_eq_left ny]
    have := (fma_shl1_nan b).1 ny
    refine (fma_nan_result ?_ hk).symm
    unfold Binary64.fma; rw [Builtins.Float.decode64_nan b this]
    cases Binary64.decode a <;> rfl
  rw [ite_eq_right ny]
  have ny' : b.toNat % 2 ^ 63 ≤ 0x7ff0000000000000 := by
    have := (not_congr (fma_shl1_nan b)).1 ny; omega
  have dx := fma_decode_cls a nx'
  have dy := fma_decode_cls b ny'
  generalize hsx : Binary64.sign a = sx at dx
  generalize hsy : Binary64.sign b = sy at dy
  -- the zero test: one factor is infinite, so `|x| ^ |y| = ∞` exactly for the other zero
  have hzt : ((b ^^^ a) &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) ↔
      (a.toNat % 2 ^ 63 = 0x7ff0000000000000 ∧ b.toNat % 2 ^ 63 = 0) ∨
      (b.toNat % 2 ^ 63 = 0x7ff0000000000000 ∧ a.toNat % 2 ^ 63 = 0) := by
    rw [fma_xor_abs]
    by_cases ia : a.toNat % 2 ^ 63 = 0x7ff0000000000000
    · rw [ia, fma_xor_inf]; omega
    · have ib : b.toNat % 2 ^ 63 = 0x7ff0000000000000 := by omega
      rw [ib, Nat.xor_comm, fma_xor_inf]; omega
  -- the product: NaN for `∞ · 0`, else infinite
  have hpn : (a.toNat % 2 ^ 63 = 0x7ff0000000000000 ∧ b.toNat % 2 ^ 63 = 0) ∨
      (b.toNat % 2 ^ 63 = 0x7ff0000000000000 ∧ a.toNat % 2 ^ 63 = 0) →
      Binary64.mulValue (Binary64.decode a) (Binary64.decode b) = .nan := by
    intro h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Builtins.Float.decode64_inf a h1, Builtins.Float.decode64_zero b h2]; rfl
    · rw [Builtins.Float.decode64_zero a h2, Builtins.Float.decode64_inf b h1]; rfl
  have hpi : ¬ ((a.toNat % 2 ^ 63 = 0x7ff0000000000000 ∧ b.toNat % 2 ^ 63 = 0) ∨
      (b.toNat % 2 ^ 63 = 0x7ff0000000000000 ∧ a.toNat % 2 ^ 63 = 0)) →
      Binary64.mulValue (Binary64.decode a) (Binary64.decode b) = .inf (sx ^^ sy) := by
    intro h
    rcases dx with ⟨h0, hx'⟩ | ⟨h0, h1, m, e, hx'⟩ | ⟨h0, hx'⟩ <;>
      rcases dy with ⟨h0', hy'⟩ | ⟨h0', h1', m', e', hy'⟩ | ⟨h0', hy'⟩ <;>
      first | omega | (rw [hx', hy']; rfl)
  have hsp : (b ^^^ a) &&& 0x8000000000000000#64 ||| 0x7ff0000000000000#64 =
      Binary64.infBits (sx ^^ sy) := by
    rw [fma_sp_bits, hsx, hsy, fma_inf_bits]
  by_cases ic : c >>> 52 &&& 0x7ff#64 = 0x7ff#64
  · rw [ite_eq_left ic]
    have ic' := (fma_exp_max c).1 ic
    by_cases fz : c &&& 0xfffffffffffff#64 ≠ 0#64
    · rw [ite_eq_left fz]
      have : 0x7ff0000000000000 < c.toNat % 2 ^ 63 := by
        have h1 : (c &&& 0xfffffffffffff#64).toNat ≠ 0 := fun h => fz (BitVec.eq_of_toNat_eq h)
        rw [Muldf3.toNat_sig] at h1
        omega
      refine (fma_nan_result ?_ hk).symm
      unfold Binary64.fma; rw [Builtins.Float.decode64_nan c this]
      generalize Binary64.mulValue (Binary64.decode a) (Binary64.decode b) = v
      cases v <;> rfl
    rw [ite_eq_right fz]
    have hci : c.toNat % 2 ^ 63 = 0x7ff0000000000000 := by
      have h1 : (c &&& 0xfffffffffffff#64).toNat = 0 := by
        rw [Classical.not_not.mp fz]; rfl
      rw [Muldf3.toNat_sig] at h1
      omega
    have hdz := Builtins.Float.decode64_inf c hci
    by_cases hz : (b ^^^ a) &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64
    · rw [ite_eq_left hz]
      exact (fma_nan_result (by unfold Binary64.fma; rw [hpn (hzt.1 hz)]) hk).symm
    rw [ite_eq_right hz]
    have hp := hpi (fun h => hz (hzt.2 h))
    have hsg : (b ^^^ a ^^^ c).slt 0#64 = (Binary64.sign c ^^ (sx ^^ sy)) := by
      rw [fma_slt_zero, fma_sign_xor, fma_sign_xor, hsx, hsy]
    generalize hsz : Binary64.sign c = sz at hdz hsg
    by_cases hs : (b ^^^ a ^^^ c).slt 0#64 = true
    · rw [ite_eq_left hs]
      have hne : ¬ (sx ^^ sy) = sz := by
        intro h; rw [hsg, h] at hs; cases sz <;> simp at hs
      refine (fma_nan_result ?_ hk).symm
      unfold Binary64.fma; rw [hp, hdz]
      simp only
      rw [ite_eq_right hne]
    · rw [ite_eq_right hs, hsp]
      have heq : (sx ^^ sy) = sz := by
        revert hs; rw [hsg]; clear hsg hdz hsz hsp hp hsx hsy dx dy
        cases sz <;> cases sx <;> cases sy <;> decide
      refine (fma_result_of ?_ (fma_infBits_not_nan _)).symm
      unfold Binary64.fma; rw [hp, hdz]
      simp only
      rw [ite_eq_left heq]
  · rw [ite_eq_right ic]
    have ic' : c.toNat % 2 ^ 63 < 0x7ff0000000000000 := by
      have := (not_congr (fma_exp_max c)).1 ic; omega
    by_cases hz : (b ^^^ a) &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64
    · rw [ite_eq_left hz]
      exact (fma_nan_result (by unfold Binary64.fma; rw [hpn (hzt.1 hz)]) hk).symm
    rw [ite_eq_right hz, hsp]
    have hp := hpi (fun h => hz (hzt.2 h))
    refine (fma_result_of ?_ (fma_infBits_not_nan _)).symm
    unfold Binary64.fma; rw [hp]
    rcases fma_decode_cls c (by omega) with ⟨-, h⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h]
    · omega


/-- The result where the model gives a NaN and the bytecode keeps `z`. -/
theorem fma_keep_result {x y z : Binary64.Bits} (h : Binary64.fma x y z = Binary64.nanBits)
    (hk : fmaKeep x y z) : fmaResult x y z = z := by
  unfold fmaResult; rw [h, ite_eq_left (by decide), ite_eq_left hk]

/-- The product of finite factors is neither NaN nor infinite. -/
theorem fma_prod_fin (a b : BitVec 64) (ha : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    (∃ s, Binary64.mulValue (Binary64.decode a) (Binary64.decode b) = .zero s) ∨
    (∃ s m e, Binary64.mulValue (Binary64.decode a) (Binary64.decode b) = .finite s m e) := by
  rcases fma_decode_cls a (by omega) with ⟨-, hx⟩ | ⟨-, -, m, e, hx⟩ | ⟨h, -⟩ <;>
    rcases fma_decode_cls b (by omega) with ⟨-, hy⟩ | ⟨-, -, m', e', hy⟩ | ⟨h', -⟩ <;>
    first | omega | (rw [hx, hy]; first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, _, _, rfl⟩)

/-- `z << 12` is positive exactly for a signaling NaN fraction (nonzero, below `2^51`). -/
theorem fma_shl12_pos (c : BitVec 64) :
    (0#64).slt (c <<< 12) = true ↔ 0 < c.toNat % 2 ^ 52 ∧ c.toNat % 2 ^ 52 < 2 ^ 51 := by
  have hv : (c <<< 12).toNat = c.toNat % 2 ^ 52 * 2 ^ 12 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 64 = 2 ^ 52 * 2 ^ 12 by decide, Nat.mul_mod_mul_right]
  rw [BitVec.slt, show (0#64).toInt = 0 from rfl, BitVec.toInt_eq_toNat_cond, hv]
  have : c.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  split <;> simp only [decide_eq_true_eq] <;> omega

/-- **Finite factors, an infinite or NaN `z`.** -/
theorem fma_zspec_eq (a b c : BitVec 64) (ha : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 < 0x7ff0000000000000) (hc : 0x7ff0000000000000 ≤ c.toNat % 2 ^ 63) :
    fmaZSpec c c = fmaResult a b c := by
  have hMc : c.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
  have hf : c.toNat % 2 ^ 52 = c.toNat % 2 ^ 63 - 0x7ff0000000000000 := by omega
  have hnan : 0x7ff0000000000000 < c.toNat % 2 ^ 63 →
      Binary64.fma a b c = Binary64.nanBits := by
    intro h
    unfold Binary64.fma; rw [Builtins.Float.decode64_nan c h]
    generalize Binary64.mulValue (Binary64.decode a) (Binary64.decode b) = v
    cases v <;> rfl
  unfold fmaZSpec
  by_cases hs : (0#64).slt (c <<< 12) = true
  · rw [ite_eq_left hs]
    have := (fma_shl12_pos c).1 hs
    exact (fma_nan_result (hnan (by omega)) (by unfold fmaKeep; omega)).symm
  · rw [ite_eq_right hs]
    have := (not_congr (fma_shl12_pos c)).1 hs
    by_cases hi : c.toNat % 2 ^ 63 = 0x7ff0000000000000
    · refine (fma_result_of ?_ (fma_not_nan_of_mag c (by omega))).symm
      unfold Binary64.fma; rw [Builtins.Float.decode64_inf c hi]
      rcases fma_prod_fin a b ha hb with ⟨s, hp⟩ | ⟨s, m, e, hp⟩ <;> rw [hp]
    · exact (fma_keep_result (hnan (by omega)) (by unfold fmaKeep; omega)).symm

/-- The product `p` of `fmaZ0`, in the bytecode's order, is `fmaMain`'s. -/
theorem fma_z0_prod (al ah bl bh : BitVec 64) :
    ah * bl + (bl * al) >>> 32 + bh * al = al * bh + ah * bl + (al * bl) >>> 32 ∧
    bh * ah = ah * bh := by
  refine ⟨?_, BitVec.mul_comm _ _⟩
  rw [BitVec.mul_comm bl al, BitVec.mul_comm bh al]
  ac_rfl

/-- **`z = ±0`.** The product of the unpacked factors, rounded: `fmaZ0` is the result. -/
theorem fma_z0_eq (a b c : BitVec 64) (hx1 : 0 < a.toNat % 2 ^ 63)
    (hx2 : a.toNat % 2 ^ 63 < 0x7ff0000000000000) (hy1 : 0 < b.toNat % 2 ^ 63)
    (hy2 : b.toNat % 2 ^ 63 < 0x7ff0000000000000) (hc0 : c.toNat % 2 ^ 63 = 0) :
    fmaZ0 ((((a &&& 0x7fffffffffffffff#64) + 0x7ff0000000000000#64) >>> 63) <<< 52 |||
        a &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64)
      (a &&& 0x7fffffffffffffff#64) (b &&& 0x7fffffffffffffff#64)
      ((((b &&& 0x7fffffffffffffff#64) + 0x7ff0000000000000#64) >>> 63) <<< 52 |||
        b &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64)
      ((((a &&& 0x7fffffffffffffff#64) + 0x7ff0000000000000#64) >>> 63) ^^^ 1#64 |||
        a >>> 52 &&& 0x7ff#64)
      ((((b &&& 0x7fffffffffffffff#64) + 0x7ff0000000000000#64) >>> 63) ^^^ 1#64 |||
        b >>> 52 &&& 0x7ff#64)
      ((b ^^^ a) &&& 0x8000000000000000#64) = fmaResult a b c := by
  have hfa := fma_flag_abs_toNat a
  have hfb := fma_flag_abs_toNat b
  generalize ((a &&& 0x7fffffffffffffff#64) + 0x7ff0000000000000#64) >>> 63 = ta at hfa
  generalize ((b &&& 0x7fffffffffffffff#64) + 0x7ff0000000000000#64) >>> 63 = tb at hfb
  have hal := fma_lo22 (a &&& 0x7fffffffffffffff#64)
    (ta <<< 52 ||| a &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64)
    (fma_unpack_lo a ta 22 (by decide)).symm
  have hbl := fma_lo23 (b &&& 0x7fffffffffffffff#64)
    (tb <<< 52 ||| b &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64)
    (fma_unpack_lo b tb 23 (by decide)).symm
  have hma := fma_unpack_sig a ta hfa
  have hmb := fma_unpack_sig b tb hfb
  rw [← fma_abs_frac] at hma hmb
  unfold fmaZ0
  simp only []
  rw [hal, hbl]
  generalize hma' : ta <<< 52 ||| a &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64 = ma at hma
  generalize hmb' : tb <<< 52 ||| b &&& 0x7fffffffffffffff#64 &&& 0xfffffffffffff#64 = mb at hmb
  obtain ⟨hmid, hhh⟩ := fma_z0_prod (ma <<< 42 >>> 32) (ma >>> 22) (mb <<< 41 >>> 32) (mb >>> 23)
  rw [hmid, hhh, BitVec.mul_comm (mb <<< 41 >>> 32) (ma <<< 42 >>> 32)]
  have hUa : fmaUM (a.toNat % 2 ^ 63) < 2 ^ 53 := by unfold fmaUM; split <;> omega
  have hUb : fmaUM (b.toNat % 2 ^ 63) < 2 ^ 53 := by unfold fmaUM; split <;> omega
  have hmul := fma_mul_eq ma mb (by rw [hma]; exact hUa) (by rw [hmb]; exact hUb)
  rw [hma, hmb] at hmul
  generalize ((ma <<< 42 >>> 32 * mb >>> 23 + ma >>> 22 * mb <<< 41 >>> 32 +
          (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) >>> 32) >>> 32 + ma >>> 22 * mb >>> 23) = ph
    at hmul ⊢
  generalize ((ma <<< 42 >>> 32 * mb >>> 23 + ma >>> 22 * mb <<< 41 >>> 32 +
          (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) >>> 32) <<< 32 |||
        (ma <<< 42 >>> 32 * mb <<< 41 >>> 32) <<< 32 >>> 32) = pl at hmul ⊢
  -- the exponent
  obtain ⟨hea, hUEa⟩ := fma_unpack_exp_toInt a ta hx2 hfa
  obtain ⟨heb, hUEb⟩ := fma_unpack_exp_toInt b tb hy2 hfb
  have hUE1 : ∀ M, 1 ≤ fmaUE M := by intro M; unfold fmaUE; split <;> omega
  have hUEa1 := hUE1 (a.toNat % 2 ^ 63)
  have hUEb1 := hUE1 (b.toNat % 2 ^ 63)
  have he : ((tb ^^^ 1#64 ||| b >>> 52 &&& 0x7ff#64) + (ta ^^^ 1#64 ||| a >>> 52 &&& 0x7ff#64) +
      0xfffffffffffffc02#64).toInt =
      (fmaUE (a.toNat % 2 ^ 63) : Int) + fmaUE (b.toNat % 2 ^ 63) - 1022 := by
    have hk : (0xfffffffffffffc02#64).toInt = -1022 := rfl
    rw [Muldf3.toInt_add_const (Muldf3.toInt_add_eq heb hea (by omega) (by omega) (by omega)
      (by omega) rfl) _ (by omega) (by omega) (by rw [hk]; omega) (by rw [hk]; omega), hk]
    omega
  -- the product's value
  have hP1 : 1 ≤ fmaUM (a.toNat % 2 ^ 63) * fmaUM (b.toNat % 2 ^ 63) := by
    have h1 : 1 ≤ fmaUM (a.toNat % 2 ^ 63) := by unfold fmaUM; split <;> omega
    have h2 : 1 ≤ fmaUM (b.toNat % 2 ^ 63) := by unfold fmaUM; split <;> omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hPlt : fmaUM (a.toNat % 2 ^ 63) * fmaUM (b.toNat % 2 ^ 63) * 2 ^ 19 < 2 ^ 125 := by
    calc fmaUM (a.toNat % 2 ^ 63) * fmaUM (b.toNat % 2 ^ 63) * 2 ^ 19
        < 2 ^ 53 * 2 ^ 53 * 2 ^ 19 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt hUa hUb) (Nat.two_pow_pos _)
      _ = 2 ^ 125 := by simp only [← Nat.pow_add]
  have hph := fma_ph_lt hmul hPlt
  generalize (tb ^^^ 1#64 ||| b >>> 52 &&& 0x7ff#64) + (ta ^^^ 1#64 ||| a >>> 52 &&& 0x7ff#64) +
      0xfffffffffffffc02#64 = e at he ⊢
  have he1 : -3400 ≤ e.toInt := by rw [he]; omega
  have he2 : e.toInt ≤ 3400 := by rw [he]; omega
  rw [fma_sp_bits, fma_norm_eq _ ph pl e (by omega) he1 he2, hmul, ite_eq_right (by omega), he]
  -- the model
  unfold fmaResult
  have hz : c.toNat % 2 ^ 63 < 0x7ff0000000000000 := by omega
  rw [fma_model_fma _ _ _ hx1 hx2 hy1 hy2 hz,
    ite_eq_right (by rw [fmaModel_not_nan]; decide)]
  unfold fmaModel
  rw [ite_eq_left (by unfold fmaUM; rw [hc0]; rfl)]
  rw [show ((fmaUE (a.toNat % 2 ^ 63) : Int) + fmaUE (b.toNat % 2 ^ 63) - 1022 - 1147) =
      ((fmaUE (a.toNat % 2 ^ 63) : Int) + fmaUE (b.toNat % 2 ^ 63) - 2150) - ((19 : Nat) : Int) by
    omega, Binary64.roundExact_mul_pow]

/-- **Finite operands of the special block.** -/
theorem fma_fin_eq (a b c : BitVec 64) (ha : a.toNat % 2 ^ 63 < 0x7ff0000000000000)
    (hb : b.toNat % 2 ^ 63 < 0x7ff0000000000000) (hc : c.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    fmaFin a b c (a >>> 52 &&& 0x7ff#64) (b >>> 52 &&& 0x7ff#64) (c >>> 52 &&& 0x7ff#64) =
      fmaResult a b c := by
  have hA := Muldf3.toNat_abs a
  have hB := Muldf3.toNat_abs b
  have hC := Muldf3.toNat_abs c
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
  unfold fmaFin
  simp only []
  -- a zero product
  by_cases h0 : a &&& 0x7fffffffffffffff#64 = 0#64 ∨ b &&& 0x7fffffffffffffff#64 = 0#64
  · rw [ite_eq_left h0]
    unfold fmaZeroP
    have h0' : a.toNat % 2 ^ 63 = 0 ∨ b.toNat % 2 ^ 63 = 0 := by
      rcases h0 with h | h
      · exact Or.inl (hza.1 h)
      · exact Or.inr (hzb.1 h)
    have hpz : Binary64.mulValue (Binary64.decode a) (Binary64.decode b) =
        .zero (Binary64.sign a ^^ Binary64.sign b) := by
      rcases fma_decode_cls a (by omega) with ⟨hx0, hx'⟩ | ⟨hx0, -, m, e, hx'⟩ | ⟨h, -⟩ <;>
        rcases fma_decode_cls b (by omega) with ⟨hy0, hy'⟩ | ⟨hy0, -, m', e', hy'⟩ | ⟨h', -⟩ <;>
        first | omega | (rw [hx', hy']; rfl)
    by_cases zc : c &&& 0x7fffffffffffffff#64 = 0#64
    · rw [ite_eq_left zc, fma_zero_bits]
      refine (fma_result_of ?_ (fma_zeroBits_not_nan _)).symm
      unfold Binary64.fma; rw [hpz, Builtins.Float.decode64_zero c (hzc.1 zc)]
    · rw [ite_eq_right zc]
      have hzc' : c.toNat % 2 ^ 63 ≠ 0 := fun h => zc (hzc.2 h)
      refine (fma_result_of ?_ (fma_not_nan_of_mag c (by omega))).symm
      unfold Binary64.fma; rw [hpz]
      rcases fma_decode_cls c (by omega) with ⟨h, -⟩ | ⟨-, -, m, e, h⟩ | ⟨h, -⟩
      · omega
      · rw [h]
      · omega
  rw [ite_eq_right h0]
  have hxa : 0 < a.toNat % 2 ^ 63 := by
    have : ¬ a.toNat % 2 ^ 63 = 0 := fun h => h0 (Or.inl (hza.2 h)); omega
  have hyb : 0 < b.toNat % 2 ^ 63 := by
    have : ¬ b.toNat % 2 ^ 63 = 0 := fun h => h0 (Or.inr (hzb.2 h)); omega
  by_cases zc : c &&& 0x7fffffffffffffff#64 = 0#64
  · -- `z = ±0`
    rw [ite_eq_left zc]
    exact fma_z0_eq a b c hxa ha hyb hb (hzc.1 zc)
  rw [ite_eq_right zc]
  -- the unpacking of `z`
  unfold fmaUnpackZ
  simp only []
  have hfa := fma_flag_abs_toNat a
  have hfb := fma_flag_abs_toNat b
  have hfc := fma_flag_toNat c
  obtain ⟨hea, hUEa⟩ := fma_unpack_exp_toInt a _ ha hfa
  obtain ⟨heb, hUEb⟩ := fma_unpack_exp_toInt b _ hb hfb
  obtain ⟨hec, hUEc⟩ := fma_unpack_exp_toInt c _ hc hfc
  have hUE1 : ∀ M, 1 ≤ fmaUE M := by intro M; unfold fmaUE; split <;> omega
  have hD := fma_cold_D _ _ _ _ _ _ hea heb hec hUEa hUEb hUEc
  have hsgw := fma_sg_eq a b c
  have hma := fma_unpack_sig a _ hfa
  have hmb := fma_unpack_sig b _ hfb
  rw [← fma_abs_frac] at hma hmb
  have hUEc' := fma_unpack_exp c _ hfc
  have e1 := fma_finite_eq a b c _ _ _ _ _ hxa ha hyb hb hc hma hmb (fma_unpack_sig c _ hfc)
    hD hUEc'
  rw [hsgw]
  exact e1

/-- The special-operand block computes the result, for every input. -/
theorem fma_cold_eq (a b c : BitVec 64) :
    fmaCold a b c (a >>> 52 &&& 0x7ff#64) (b >>> 52 &&& 0x7ff#64) (c >>> 52 &&& 0x7ff#64) =
      fmaResult a b c := by
  unfold fmaCold
  by_cases ia : a >>> 52 &&& 0x7ff#64 = 0x7ff#64
  · rw [ite_eq_left ia]; exact fma_inf_eq a b c (Or.inl ((fma_exp_max a).1 ia))
  rw [ite_eq_right ia]
  by_cases ib : b >>> 52 &&& 0x7ff#64 = 0x7ff#64
  · rw [ite_eq_left ib]; exact fma_inf_eq a b c (Or.inr ((fma_exp_max b).1 ib))
  rw [ite_eq_right ib]
  have ha : a.toNat % 2 ^ 63 < 0x7ff0000000000000 := by
    have := (not_congr (fma_exp_max a)).1 ia; omega
  have hb : b.toNat % 2 ^ 63 < 0x7ff0000000000000 := by
    have := (not_congr (fma_exp_max b)).1 ib; omega
  by_cases ic : c >>> 52 &&& 0x7ff#64 = 0x7ff#64
  · rw [ite_eq_left ic]; exact fma_zspec_eq a b c ha hb ((fma_exp_max c).1 ic)
  rw [ite_eq_right ic]
  have hc : c.toNat % 2 ^ 63 < 0x7ff0000000000000 := by
    have := (not_congr (fma_exp_max c)).1 ic; omega
  exact fma_fin_eq a b c ha hb hc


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
a NaN: the bytecode returns `z` for a quiet NaN `z` with finite factors, else
`0x7ff8000000000000`). -/
theorem fmaImpl_agrees (a b c : BitVec 64) :
    Binary64.AgreesQNaN (Binary64.fma a b c) (fmaImpl a b c) := by
  rw [fmaImpl_eq]
  unfold fmaResult Binary64.AgreesQNaN
  split
  · split
    · rename_i hk
      unfold Binary64.isQuietNaN
      unfold fmaKeep at hk
      exact decide_eq_true hk.2.2
    · decide
  · rfl

end Builtins.Float.Fma
