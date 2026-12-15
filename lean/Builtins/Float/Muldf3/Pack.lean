import Builtins.Float.Muldf3.Impl
import Builtins.Float.Round

/-!
# `__muldf3`, layer 2: rounding and packing (proved)

`muldf3Round_eq`: the transcription's `muldf3Round sign H Lo e` (from the overflow test to
the end of `src/float/muldf3.rs`) is the model's `roundExact s (H·2^64 + Lo) (E - 1139)`,
for a normalized high word `H ∈ [2^52, 2^53)`, any low word `Lo`, the sign bit of `s`, and
an exponent register `e` holding the signed value `E ∈ [-1200, 4200]`. That is: the
builtin's 128-bit significand `N = H·2^64 + Lo` has its leading bit at `116`, and `E` is
the biased exponent of `N·2^(E - 1139)` (`116 + (E - 1139) + 1023 = E`).

* `E ≥ 0x7ff`: `±∞` both sides (`roundExact_normal` overflows).
* `1 ≤ E ≤ 0x7fe` (normal result): the builtin packs `(E - 1)·2^52 + H` and adds the
  round-to-nearest-even increment of `Lo` (round bit 63); `roundExact_normal` with
  `P = 116` gives `(E - 1)·2^52 + shiftRightRNE N 64`, which `shiftRightRNE_eq_add`
  splits the same way. A carry into `2047·2^52` is the infinity pattern on both sides.
* `E ≤ 0` (subnormal result): the model's quantum is `2^-1074`, so it rounds `N` by
  `64 + shift` bits with `shift = 1 - E` (`roundExact_sub`). For `shift ≥ 64` that is `0`
  (`shiftRightRNE_small`), the builtin's early `±0`. Otherwise the builtin shifts the
  128-bit pair right by `shift`, or-ing a sticky bit for the `shift` bits of `Lo` it drops
  into bit 0 of the new low word (`sub_round`): the new low word's bit 63 is the model's
  round bit and its low 63 bits are nonzero exactly when the model's sticky bits are.
  A carry to `2^52` is `MIN_POSITIVE`'s pattern on both sides.
-/

namespace Builtins.Float.Muldf3

open Ieee754.Binary64

/-! ## Register facts -/

/-- The unsigned value of a register holding the signed value `i`. -/
theorem toNat_of_toInt {x : BitVec 64} {i : Int} (h : x.toInt = i) :
    (x.toNat : Int) = i % 2 ^ 64 := by
  rw [BitVec.toInt_eq_toNat_cond] at h
  have := x.isLt
  split at h <;> omega

/-- A 64-bit pattern whose unsigned value is `i mod 2^64` has signed value `i`, for `i`
in the signed range. -/
theorem toInt_of_toNat {x : BitVec 64} {i : Int} (h : (x.toNat : Int) = i % 2 ^ 64)
    (h1 : -2 ^ 63 ≤ i) (h2 : i < 2 ^ 63) : x.toInt = i := by
  rw [BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

/-- Adding a constant to a register holding a small signed value. -/
theorem toInt_add_const {x : BitVec 64} {i : Int} (h : x.toInt = i) (c : BitVec 64)
    (h1 : -2 ^ 62 ≤ i) (h2 : i < 2 ^ 62) (hc1 : -2 ^ 62 ≤ c.toInt) (hc2 : c.toInt < 2 ^ 62) :
    (x + c).toInt = i + c.toInt := by
  rw [BitVec.toInt_add, h, Int.bmod_eq_of_le (by omega) (by omega)]

/-- `(0x7fe).slt e`: the exponent is at least `0x7ff`. -/
theorem slt_7fe {e : BitVec 64} {E : Int} (he : e.toInt = E) :
    (0x7fe#64).slt e = decide (2046 < E) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, he, decide_eq_true_iff]
  rw [show (0x7fe#64).toInt = 2046 from rfl]

/-- `e.slt 1`: the exponent is at most `0`. -/
theorem slt_1 {e : BitVec 64} {E : Int} (he : e.toInt = E) :
    e.slt 1#64 = decide (E < 1) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, he, decide_eq_true_iff]
  rw [show (1#64).toInt = 1 from rfl]

/-! ## Packing -/

/-- Setting the sign bit of a value below `2^63`. -/
theorem toNat_or_signBit (s : Bool) {x : BitVec 64} (hx : x.toNat < 2 ^ 63) :
    (x ||| BitVec.ofNat 64 (signBit s)).toNat = signBit s + x.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_ofNat]
  cases s
  · simp [signBit]
  · simp only [signBit, ↓reduceIte]
    rw [Nat.mod_eq_of_lt (show 2 ^ 63 < 2 ^ 64 by decide), Nat.or_two_pow_eq_add_of_lt hx,
      Nat.add_comm]

theorem signBit_le (s : Bool) : signBit s ≤ 2 ^ 63 := by cases s <;> simp [signBit]

/-- `muldf3Pack` in `Nat`: the sign bit, the packed value and the round-to-nearest-even
increment of `lo` (round bit 63). -/
theorem muldf3Pack_eq (s : Bool) (hi lo : BitVec 64) (hh : hi.toNat < 2 ^ 63 - 1) :
    muldf3Pack (BitVec.ofNat 64 (signBit s)) hi lo =
      BitVec.ofNat 64 (signBit s + (hi.toNat +
        if 2 ^ 63 < lo.toNat ∨ (lo.toNat = 2 ^ 63 ∧ hi.toNat % 2 = 1) then 1 else 0)) := by
  have hor := toNat_or_signBit s (x := hi) (by omega)
  have hsb := signBit_le s
  unfold muldf3Pack
  have h63 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  by_cases h1 : 0x8000000000000000#64 < lo
  · rw [BitVec.lt_def, h63] at h1
    rw [ite_eq_left (by rw [BitVec.lt_def, h63]; exact h1), BitVec.toNat_add, hor,
      ite_eq_left (Or.inl h1)]
    simp only [BitVec.toNat_ofNat, Nat.reducePow] at hsb hh ⊢
    omega
  · rw [BitVec.lt_def, h63] at h1
    rw [ite_eq_right (by rw [BitVec.lt_def, h63]; exact h1)]
    by_cases h2 : lo = 0x8000000000000000#64
    · have h2' : lo.toNat = 2 ^ 63 := by rw [h2]; rfl
      rw [ite_eq_left h2, BitVec.toNat_add, hor, BitVec.toNat_and,
        show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
      by_cases ho : hi.toNat % 2 = 1
      · rw [ite_eq_left (Or.inr ⟨h2', ho⟩)]
        simp only [Nat.reducePow] at hsb hh ⊢; omega
      · rw [ite_eq_right (by omega)]
        simp only [Nat.reducePow] at hsb hh ⊢; omega
    · have h2' : lo.toNat ≠ 2 ^ 63 := fun h => h2 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      rw [ite_eq_right h2, hor, ite_eq_right (by simp only [Nat.reducePow] at h1 h2' ⊢; omega)]
      simp only [Nat.reducePow] at hsb hh ⊢; omega

/-- `sign | INFINITY` is the model's infinity. -/
theorem signBit_or_inf (s : Bool) :
    BitVec.ofNat 64 (signBit s) ||| 0x7ff0000000000000#64 = infBits s := by
  cases s <;> decide

/-! ## The model's subnormal rounding -/

/-- Rounding by `K` bits a value below `2^(K-1)` gives `0`. -/
theorem shiftRightRNE_small {m K : Nat} (hK : 0 < K) (h : m < 2 ^ (K - 1)) :
    shiftRightRNE m K = 0 := by
  have hk : 2 ^ (K - 1) < 2 ^ K := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [shiftRightRNE_eq_add m hK, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ite_eq_right (by omega)]

/-- The model's subnormal rounding of a significand with leading bit `116` at a biased
exponent `E ≤ 0`: quantum `2^-1074`, so the result is the significand rounded by `65 - E`
bits under the sign (a carry to `2^52` is `MIN_POSITIVE`'s pattern). -/
theorem roundExact_sub (s : Bool) {N : Nat} {E : Int} (h1 : 2 ^ 116 ≤ N)
    (h2 : N < 2 ^ 117) (hE : E ≤ 0) :
    roundExact s N (E - 1139) =
      BitVec.ofNat 64 (signBit s + shiftRightRNE N (65 - E).toNat) := by
  have hm : N ≠ 0 := by have := Nat.two_pow_pos 116; omega
  have hlog : Nat.log2 N = 116 := log2_eq_of_bounds h1 h2
  have hq : quantum ((Nat.log2 N : Int) + (E - 1139)) = -1074 := by
    rw [hlog]; unfold quantum; omega
  have hmant : roundMant N (E - 1139) (-1074) = shiftRightRNE N (65 - E).toNat := by
    unfold roundMant; rw [ite_eq_right (by omega)]; congr 1; omega
  have hr : shiftRightRNE N (65 - E).toNat ≤ 2 ^ 52 := by
    have := shiftRightRNE_le N (65 - E).toNat
    have : N / 2 ^ (65 - E).toNat < 2 ^ 52 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      calc N < 2 ^ 117 := h2
        _ = 2 ^ 52 * 2 ^ 65 := by decide
        _ ≤ 2 ^ 52 * 2 ^ (65 - E).toNat :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  rw [roundExact_eq_roundMant, ite_eq_right hm, hq, hmant]
  generalize shiftRightRNE N (65 - E).toNat = r at hr
  unfold pack
  rw [ite_eq_right (show ¬ r = 2 ^ 53 by simp only [Nat.reducePow] at hr ⊢; omega)]
  by_cases hl : r < 2 ^ 52
  · rw [ite_eq_left hl]
  · rw [ite_eq_right hl]
    have : r = 2 ^ 52 := by omega
    subst this
    simp only
    rw [ite_eq_right (by omega)]
    congr 1

/-! ## The builtin's subnormal shift -/

/-- `X ||| 1` sets bit 0. -/
theorem or_one_eq (X : Nat) : X ||| 1 = X + if X % 2 = 0 then 1 else 0 := by
  have hX : X = (X / 2) <<< 1 + X % 2 := by rw [Nat.shiftLeft_eq]; omega
  have h1 : (X / 2) <<< 1 + 1 = (X / 2) <<< 1 ||| 1 :=
    Nat.shiftLeft_add_eq_or_of_lt (by decide) _
  by_cases h : X % 2 = 0
  · rw [ite_eq_left h]
    rw [h, Nat.add_zero] at hX
    conv => lhs; rw [hX]
    rw [← h1, ← hX]
  · rw [ite_eq_right h]
    have h' : X % 2 = 1 := by omega
    rw [h'] at hX
    conv => lhs; rw [hX, h1, Nat.or_assoc, Nat.or_self, ← h1, ← hX]
    rfl

/-- The builtin's subnormal shift by `s ∈ [1, 63]` of the pair `(H, Lo)`: the new high
word `H / 2^s` and the new low word `X` (the dropped bits of `H` above the kept bits of
`Lo`), with a sticky bit or-ed into bit 0 when a bit of `Lo` was dropped. Its
round-to-nearest-even increment is the model's rounding of `H·2^64 + Lo` by `64 + s`
bits. -/
theorem sub_round (H Lo s : Nat) (hs1 : 1 ≤ s) (hs2 : s ≤ 63) (hL : Lo < 2 ^ 64) :
    shiftRightRNE (H * 2 ^ 64 + Lo) (64 + s) = H / 2 ^ s +
      (if 2 ^ 63 < (if Lo % 2 ^ s = 0 then H % 2 ^ s * 2 ^ (64 - s) + Lo / 2 ^ s
          else (H % 2 ^ s * 2 ^ (64 - s) + Lo / 2 ^ s) ||| 1) ∨
        ((if Lo % 2 ^ s = 0 then H % 2 ^ s * 2 ^ (64 - s) + Lo / 2 ^ s
          else (H % 2 ^ s * 2 ^ (64 - s) + Lo / 2 ^ s) ||| 1) = 2 ^ 63 ∧
          H / 2 ^ s % 2 = 1) then 1 else 0) := by
  rw [shiftRightRNE_eq_add _ (by omega)]
  have hP := Nat.two_pow_pos s
  have hK : 2 ^ (64 + s) = 2 ^ s * 2 ^ 64 := by rw [← Nat.pow_add, Nat.add_comm]
  have hK1 : 2 ^ (64 + s - 1) = 2 ^ 63 * 2 ^ s := by
    rw [← Nat.pow_add]; congr 1; omega
  have h64 : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  -- `H = B·2^s + A`: the kept bits `B` and the dropped bits `A` of `H`
  have hH := (Nat.div_add_mod' H (2 ^ s)).symm
  have hA := Nat.mod_lt H hP
  generalize H / 2 ^ s = B at hH ⊢
  generalize H % 2 ^ s = A at hH hA ⊢
  subst hH
  have hbound : A * 2 ^ 64 + Lo < 2 ^ s * 2 ^ 64 := by
    have := Nat.mul_le_mul_right (2 ^ 64) (show A + 1 ≤ 2 ^ s by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hN : (B * 2 ^ s + A) * 2 ^ 64 + Lo = (A * 2 ^ 64 + Lo) + 2 ^ s * 2 ^ 64 * B := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ s * 2 ^ 64) B]; omega
  have hdiv : ((B * 2 ^ s + A) * 2 ^ 64 + Lo) / 2 ^ (64 + s) = B := by
    rw [hN, hK, Nat.add_mul_div_left _ _ (Nat.mul_pos hP (by decide)),
      Nat.div_eq_of_lt hbound, Nat.zero_add]
  have hmod : ((B * 2 ^ s + A) * 2 ^ 64 + Lo) % 2 ^ (64 + s) =
      (A * 2 ^ (64 - s) + Lo / 2 ^ s) * 2 ^ s + Lo % 2 ^ s := by
    rw [hN, hK, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound, h64]
    have hL' := (Nat.div_add_mod' Lo (2 ^ s)).symm
    rw [Nat.add_mul, ← Nat.mul_assoc]
    omega
  rw [hdiv, hmod, hK1]
  generalize A * 2 ^ (64 - s) + Lo / 2 ^ s = X
  have hr := Nat.mod_lt Lo hP
  generalize Lo % 2 ^ s = r at hr ⊢
  generalize 2 ^ s = P at hP hr ⊢
  generalize B % 2 = q
  congr 1
  by_cases hr0 : r = 0
  · subst hr0
    rw [ite_eq_left rfl, Nat.add_zero]
    have c1 : 2 ^ 63 * P ≤ X * P ↔ 2 ^ 63 ≤ X := Nat.mul_le_mul_right_iff hP
    have c2 : X * P = 2 ^ 63 * P ↔ X = 2 ^ 63 := ⟨Nat.eq_of_mul_eq_mul_right hP, fun h => by rw [h]⟩
    simp only [ne_eq, c1, c2]
    split <;> split <;> omega
  · rw [ite_eq_right hr0, or_one_eq]
    have hX : 2 ^ 63 ≤ X → 2 ^ 63 * P ≤ X * P := fun h => Nat.mul_le_mul_right _ h
    have hX' : X < 2 ^ 63 → X * P + P ≤ 2 ^ 63 * P := fun h => by
      have := Nat.mul_le_mul_right P (show X + 1 ≤ 2 ^ 63 by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    by_cases h : 2 ^ 63 ≤ X
    · have := hX h
      rw [ite_eq_left (by omega), ite_eq_left (by split <;> omega)]
    · have := hX' (by omega)
      rw [ite_eq_right (by omega), ite_eq_right (by split <;> omega)]

/-! ## Register shifts in `Nat` -/

theorem toNat_shr (x n : BitVec 64) {k : Nat} (hn : n.toNat = k) (hk : k < 64) :
    (shr x n).toNat = x.toNat / 2 ^ k := by
  unfold shr
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hn, Nat.mod_eq_of_lt hk]

/-- Shifting left by `64 - s` keeps the low `s` bits. -/
theorem toNat_shl (x n : BitVec 64) {s : Nat} (hn : n.toNat = 64 - s) (hs1 : 1 ≤ s)
    (hs2 : s ≤ 63) : (shl x n).toNat = x.toNat % 2 ^ s * 2 ^ (64 - s) := by
  unfold shl
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hn, Nat.mod_eq_of_lt (show 64 - s < 64 by omega),
    show 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) by rw [← Nat.pow_add]; congr 1; omega,
    Nat.mul_mod_mul_right]

/-- The builtin's new low word after the subnormal shift by `s` (see `sub_round`). -/
theorem subLo_toNat (H Lo shift back : BitVec 64) {s : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ 63)
    (hsh : shift.toNat = s) (hb : back.toNat = 64 - s) :
    ((shl H back ||| shr Lo shift) ||| (if shl Lo back = 0#64 then 0#64 else 1#64)).toNat =
      if Lo.toNat % 2 ^ s = 0 then H.toNat % 2 ^ s * 2 ^ (64 - s) + Lo.toNat / 2 ^ s
      else (H.toNat % 2 ^ s * 2 ^ (64 - s) + Lo.toNat / 2 ^ s) ||| 1 := by
  have hp := Nat.two_pow_pos (64 - s)
  have hlt : Lo.toNat / 2 ^ s < 2 ^ (64 - s) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).2
    rw [← Nat.pow_add, show 64 - s + s = 64 by omega]; exact Lo.isLt
  have hor : (shl H back ||| shr Lo shift).toNat =
      H.toNat % 2 ^ s * 2 ^ (64 - s) + Lo.toNat / 2 ^ s := by
    rw [BitVec.toNat_or, toNat_shl H back hb hs1 hs2, toNat_shr Lo shift hsh (by omega),
      ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hlt]
  have hz : shl Lo back = 0#64 ↔ Lo.toNat % 2 ^ s = 0 := by
    rw [← BitVec.toNat_inj, toNat_shl Lo back hb hs1 hs2, BitVec.toNat_zero, Nat.mul_eq_zero]
    omega
  rw [BitVec.toNat_or, hor]
  by_cases h : Lo.toNat % 2 ^ s = 0
  · rw [ite_eq_left (hz.2 h), ite_eq_left h, BitVec.toNat_zero, Nat.or_zero]
  · rw [ite_eq_right (mt hz.1 h), ite_eq_right h]; rfl

/-! ## Rounding and packing -/

/-- The 128-bit significand's binade (lower end). -/
theorem N_lo {H : BitVec 64} (hH1 : 2 ^ 52 ≤ H.toNat) (Lo : BitVec 64) :
    2 ^ 116 ≤ H.toNat * 2 ^ 64 + Lo.toNat := by omega

/-- The 128-bit significand's binade (upper end). -/
theorem N_hi {H : BitVec 64} (hH2 : H.toNat < 2 ^ 53) (Lo : BitVec 64) :
    H.toNat * 2 ^ 64 + Lo.toNat < 2 ^ 117 := by have := Lo.isLt; omega

/-- **Rounding and packing.** `muldf3Round` is the model's rounding of the 128-bit
significand `H·2^64 + Lo` (leading bit `116`) at exponent `E - 1139`, for an exponent
register holding `E ∈ [-1200, 4200]`. -/
theorem muldf3Round_eq (s : Bool) {H Lo e : BitVec 64} {E : Int} (he : e.toInt = E)
    (h1 : -1200 ≤ E) (h2 : E ≤ 4200) (hH1 : 2 ^ 52 ≤ H.toNat) (hH2 : H.toNat < 2 ^ 53) :
    muldf3Round (BitVec.ofNat 64 (signBit s)) H Lo e =
      roundExact s (H.toNat * 2 ^ 64 + Lo.toNat) (E - 1139) := by
  have hL := Lo.isLt
  -- (`omega` hits its recursion limit with the binade bounds `N_lo`, `N_hi` in context,
  -- so they are passed only where needed)
  have hen := toNat_of_toInt he
  simp only [Int.reducePow] at hen
  have hsb := signBit_le s
  unfold muldf3Round
  rw [slt_7fe he]
  by_cases hinf : 2046 < E
  · rw [decide_eq_true hinf, ite_eq_left rfl, signBit_or_inf,
      roundExact_normal s (P := 116) (E - 1139) (by omega) (N_lo hH1 Lo) (N_hi hH2 Lo) (by omega)]
    have hr := shiftRightRNE_normal_bounds (P := 116) (by omega) (N_lo hH1 Lo) (N_hi hH2 Lo)
    rw [ite_eq_left (by simp only [Nat.reducePow, Nat.reduceSub] at hr ⊢; omega)]
  rw [decide_eq_false hinf, ite_eq_right (by simp)]
  unfold muldf3RoundFinite
  rw [slt_1 he]
  by_cases hpos : 1 ≤ E
  · -- normal result
    rw [decide_eq_false (by omega), ite_eq_right (by simp)]
    have hhi : ((H &&& 0xfffffffffffff#64) ||| e <<< 52).toNat =
        (E - 1).toNat * 2 ^ 52 + H.toNat := by
      rw [BitVec.toNat_or, BitVec.toNat_and, show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_shiftLeft,
        Nat.mod_eq_of_lt (show e.toNat <<< 52 < 2 ^ 64 by simp only [Nat.shiftLeft_eq]; omega),
        Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
      omega
    rw [muldf3Pack_eq s _ _ (by simp only [hhi]; omega), hhi,
      roundExact_normal s (P := 116) (E - 1139) (by omega) (N_lo hH1 Lo) (N_hi hH2 Lo) (by omega),
      show 116 - 52 = 64 from rfl, shiftRightRNE_eq_add _ (by decide),
      show (E - 1139 + ((116 : Nat) : Int) + 1022).toNat = (E - 1).toNat by omega]
    have hd : (H.toNat * 2 ^ 64 + Lo.toNat) / 2 ^ 64 = H.toNat := by omega
    have hm : (H.toNat * 2 ^ 64 + Lo.toNat) % 2 ^ 64 = Lo.toNat := by omega
    rw [hd, hm]
    clear hd hm
    have hinc : (if 2 ^ 63 < Lo.toNat ∨
          (Lo.toNat = 2 ^ 63 ∧ ((E - 1).toNat * 2 ^ 52 + H.toNat) % 2 = 1) then 1 else 0) =
        (if 2 ^ (64 - 1) ≤ Lo.toNat ∧ (Lo.toNat ≠ 2 ^ (64 - 1) ∨ H.toNat % 2 = 1)
          then 1 else 0) := by
      simp only [Nat.reducePow, Nat.reduceSub]
      split <;> split <;> omega
    rw [hinc]
    clear hinc
    have hi1 : (if 2 ^ (64 - 1) ≤ Lo.toNat ∧ (Lo.toNat ≠ 2 ^ (64 - 1) ∨ H.toNat % 2 = 1)
      then 1 else 0) ≤ 1 := by split <;> omega
    generalize (if 2 ^ (64 - 1) ≤ Lo.toNat ∧ (Lo.toNat ≠ 2 ^ (64 - 1) ∨ H.toNat % 2 = 1)
      then 1 else 0) = inc at hi1 ⊢
    by_cases hc : 2047 * 2 ^ 52 ≤ (E - 1).toNat * 2 ^ 52 + (H.toNat + inc)
    · -- the carry reaches exactly the infinity pattern
      have hv : (E - 1).toNat * 2 ^ 52 + H.toNat + inc = 2047 * 2 ^ 52 := by omega
      rewrite [ite_eq_left (by omega), hv]
      rfl
    · rewrite [ite_eq_right (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
  · -- subnormal result or zero
    rw [decide_eq_true (by omega), ite_eq_left rfl]
    simp only
    have hsh : (1#64 - e).toNat = (1 - E).toNat := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    rw [roundExact_sub s (N_lo hH1 Lo) (N_hi hH2 Lo) (by omega)]
    by_cases hbig : 63 < 1 - E
    · rw [ite_eq_left (by simp only [BitVec.lt_def, hsh]; simp; omega),
        shiftRightRNE_small (by omega) (Nat.lt_of_lt_of_le (N_hi hH2 Lo)
          (Nat.pow_le_pow_right (by decide) (by omega))), Nat.add_zero]
    · rw [ite_eq_right (by simp only [BitVec.lt_def, hsh]; simp; omega)]
      have hback : (((e + 63#64) <<< 32) >>> 32).toNat = 64 - (1 - E).toNat := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_add,
          Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
        omega
      have hlo := subLo_toNat H Lo (1#64 - e) (((e + 63#64) <<< 32) >>> 32)
        (s := (1 - E).toNat) (by omega) (by omega) hsh hback
      have hhi := toNat_shr H (1#64 - e) hsh (by omega)
      have hhl : H.toNat / 2 ^ (1 - E).toNat < 2 ^ 52 := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
        calc H.toNat < 2 ^ 53 := hH2
          _ = 2 ^ 52 * 2 ^ 1 := by decide
          _ ≤ 2 ^ 52 * 2 ^ (1 - E).toNat :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [muldf3Pack_eq s _ _ (by simp only [hhi]; omega), hhi, hlo,
        show (65 - E).toNat = 64 + (1 - E).toNat by omega,
        sub_round _ _ _ (by omega) (by omega) hL]

end Builtins.Float.Muldf3
