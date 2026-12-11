import Builtins.Float.Divdf3.Math

/-!
# `__divdf3`: the facts behind the tight CU bound (proved)

The layer-1 variants (`Builtins/Float/Divdf3/Annot.lean`) charge 197 CUs, 11 below the
longest syntactic path, only when both operands are subnormal (`SubA ∧ SubB`). The
paths that would cost more need one of two things, and neither happens when both
operands are subnormal and finite (`specialCase a b = none`):

* **a subnormal result** (`exponent ≤ 0`: the `shift = 3 - exponent` block at
  `e + 205 .. e + 211` and the `exponent_bits = 0` slot `e + 240`, 8 CUs). Both
  normalized exponents are `12 - clz ∈ [-51, 0]`, so the result exponent is
  `1022 or 1023 + Xa - Xb ∈ [971, 1074]` (`expo_bounds_of_sub`), positive.
  `slt_expo_of_sub` and `slt_sext_expo_of_sub` are the bytecode's two tests of it,
  `rawShift_of_sub` the resulting `shift = 2`.
* **an exact tie** (`remainder = 0` and `discarded = halfway`, `e + 244 .. e + 249`,
  3 CUs more than the cheapest rounding path). With `shift = 2`, `discarded = Q mod 4`
  and `halfway = 2`. But `Q·D = N·2^54` when the remainder is `0`
  (`longDiv_eq`), and `D < 2^53`, so `2^53 ∤ D` forces `Q ≢ 2 (mod 4)`
  (`quotient_mod4_of_exact`; the odd part of `Q/2` would have to absorb `2^53`).
  `no_tie_of_sub` states it in the form of the bytecode's path conditions.

Every operand range comes from `specialCase a b = none` through the layer-2 lemmas
(`decode_cases`, `normalize_spec`, `longDiv_eq`).
-/

set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divdf3

open Ieee754.Binary64

/-! ## Operand ranges from `specialCase a b = none` -/

/-- Neither magnitude is zero, NaN or infinity. -/
theorem finite_of_none {a b : BitVec 64} (h : specialCase a b = none) :
    0 < a.toNat % 2 ^ 63 ∧ a.toNat % 2 ^ 63 < 0x7ff0000000000000 ∧
    0 < b.toNat % 2 ^ 63 ∧ b.toNat % 2 ^ 63 < 0x7ff0000000000000 := by
  rw [specialCase_eq] at h
  by_cases h1 : 0x7ff0000000000000 < a.toNat % 2 ^ 63
  · simp [h1] at h
  by_cases h2 : 0x7ff0000000000000 < b.toNat % 2 ^ 63
  · simp [h1, h2] at h
  by_cases h3 : a.toNat % 2 ^ 63 = 0x7ff0000000000000
  · simp [h1, h2, h3] at h
  by_cases h4 : b.toNat % 2 ^ 63 = 0x7ff0000000000000
  · simp [h1, h2, h3, h4] at h
  by_cases h5 : a.toNat % 2 ^ 63 = 0
  · simp [h1, h2, h3, h4, h5] at h
  by_cases h6 : b.toNat % 2 ^ 63 = 0
  · simp [h1, h2, h3, h4, h5, h6] at h
  omega

/-- A finite nonzero operand decodes as `finite`. -/
theorem decode_finite_of {x : BitVec 64} (h1 : 0 < x.toNat % 2 ^ 63)
    (h2 : x.toNat % 2 ^ 63 < 0x7ff0000000000000) :
    ∃ m e, decode x = .finite (Ieee754.Binary64.sign x) m e := by
  rcases decode_cases x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨m, e, hd, _, _⟩
  · omega
  · omega
  · omega
  · exact ⟨m, e, hd⟩

/-- The long division's operands: `D ∈ [2^52, 2^53)` and `N ∈ [D, 2D)`. -/
theorem nd_bounds {a b : BitVec 64} (h : specialCase a b = none) :
    2 ^ 52 ≤ (denom b).toNat ∧ (denom b).toNat < 2 ^ 53 ∧
    (denom b).toNat ≤ (numer a b).toNat ∧ (numer a b).toNat < 2 * (denom b).toNat := by
  obtain ⟨hA1, hA2, hB1, hB2⟩ := finite_of_none h
  obtain ⟨ma, ea, hda⟩ := decode_finite_of hA1 hA2
  obtain ⟨mb, eb, hdb⟩ := decode_finite_of hB1 hB2
  obtain ⟨ua, -, hMa, hMa1, hMa2, -⟩ := normalize_spec hda
  obtain ⟨ub, -, hMb, hMb1, hMb2, -⟩ := normalize_spec hdb
  have hD : (denom b).toNat = mb * 2 ^ ub := hMb
  rw [hD]
  unfold numer numerShift shl
  by_cases hlt : withImplicit (normSig a) < withImplicit (normSig b)
  · have hlt' : ma * 2 ^ ua < mb * 2 ^ ub := by rw [BitVec.lt_def, hMa, hMb] at hlt; exact hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), BitVec.toNat_shiftLeft, hMa, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.pow_one] at hMa1 hMa2 hMb1 hMb2 ⊢
    omega
  · have hle : mb * 2 ^ ub ≤ ma * 2 ^ ua := by
      rw [BitVec.lt_def, hMa, hMb] at hlt; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), BitVec.toNat_shiftLeft, hMa, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.pow_zero] at hMa1 hMa2 hMb1 hMb2 ⊢
    omega

/-! ## Two subnormal operands give a normal result -/

/-- A subnormal finite operand: its `clz64` is in `[12, 63]`. -/
theorem clz_bounds_of_sub {x : BitVec 64} (hE : expField x = 0#64) (h1 : 0 < x.toNat % 2 ^ 63) :
    12 ≤ (clz64 (x &&& sigMask)).toNat ∧ (clz64 (x &&& sigMask)).toNat ≤ 63 := by
  have hf : (x &&& sigMask).toNat = x.toNat % 2 ^ 52 := toNat_and_sigMask x
  have hEf : x.toNat / 2 ^ 52 % 2 ^ 11 = 0 := by rw [← toNat_expField, hE]; rfl
  have hfb : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hf0 : x.toNat % 2 ^ 52 ≠ 0 := by
    have := Nat.mod_mod_of_dvd x.toNat (show 2 ^ 52 ∣ 2 ^ 63 from Nat.pow_dvd_pow 2 (by omega))
    have := Nat.div_add_mod x.toNat (2 ^ 52)
    have := Nat.div_add_mod (x.toNat / 2 ^ 52) (2 ^ 11)
    have := Nat.div_add_mod x.toNat (2 ^ 63)
    simp only [Nat.reducePow] at *
    omega
  have hne : x &&& sigMask ≠ 0#64 := fun h' => hf0 (by rw [← hf, h']; rfl)
  rw [clz64_eq' _ hne, hf]
  have hL : Nat.log2 (x.toNat % 2 ^ 52) < 52 := (Nat.log2_lt hf0).2 hfb
  simp only [BitVec.toNat_ofNat]
  omega

/-- Both operands subnormal (and finite, nonzero): the result exponent is in
`[971, 1074]`. -/
theorem expo_bounds_of_sub {a b : BitVec 64} (h : specialCase a b = none)
    (hA : expField a = 0#64) (hB : expField b = 0#64) :
    971 ≤ (expo a b).toNat ∧ (expo a b).toNat ≤ 1074 := by
  obtain ⟨hA1, -, hB1, -⟩ := finite_of_none h
  obtain ⟨ca1, ca2⟩ := clz_bounds_of_sub hA hA1
  obtain ⟨cb1, cb2⟩ := clz_bounds_of_sub hB hB1
  unfold expo
  rw [normExp_of_sub' hA, normExp_of_sub' hB]
  generalize clz64 (a &&& sigMask) = ca at ca1 ca2
  generalize clz64 (b &&& sigMask) = cb at cb1 cb2
  split <;> bv_omega

/-- The bytecode's `exponent > 0` test (`e + 204`). -/
theorem slt_expo_of_sub {a b : BitVec 64} (h : specialCase a b = none)
    (hA : expField a = 0#64) (hB : expField b = 0#64) : (0#64).slt (expo a b) = true := by
  obtain ⟨h1, h2⟩ := expo_bounds_of_sub h hA hB
  rw [BitVec.slt_eq_decide, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond,
    BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  split <;> omega

/-- The bytecode's `exponent > 0` test on the `i32` exponent (`e + 239`). -/
theorem slt_sext_expo_of_sub {a b : BitVec 64} (h : specialCase a b = none)
    (hA : expField a = 0#64) (hB : expField b = 0#64) :
    (0#64).slt ((expo a b <<< 32).sshiftRight 32) = true := by
  obtain ⟨h1, h2⟩ := expo_bounds_of_sub h hA hB
  have hi : (expo a b).toInt = (expo a b).toNat := by
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have hs : (expo a b <<< 32).sshiftRight 32 = expo a b :=
    sext32_eq (e := expo a b) (by omega) (by omega)
  rw [hs]
  exact slt_expo_of_sub h hA hB

/-- `shift = 2`: the result is normal. -/
theorem rawShift_of_sub {a b : BitVec 64} (h : specialCase a b = none)
    (hA : expField a = 0#64) (hB : expField b = 0#64) : rawShift (expo a b) = 2#64 := by
  simp [rawShift, slt_expo_of_sub h hA hB]

/-! ## An exact quotient is never a tie -/

/-- `Q·D = N·2^54` with `0 < D < 2^53`: `Q mod 4 ≠ 2`. -/
theorem mod4_of_exact {q d n : Nat} (hd1 : 0 < d) (hd2 : d < 2 ^ 53)
    (h : q * d = n * 2 ^ 54) : q % 4 ≠ 2 := by
  intro hq
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * (2 * k + 1) := ⟨q / 4, by omega⟩
  subst hk
  have h2 : (2 * k + 1) * d = n * 2 ^ 53 := by
    rw [show (2 : Nat) ^ 54 = 2 * 2 ^ 53 by decide] at h
    have : 2 * ((2 * k + 1) * d) = 2 * (n * 2 ^ 53) := by
      rw [← Nat.mul_assoc, h, Nat.mul_left_comm]
    omega
  have hcop : Nat.Coprime (2 ^ 53) (2 * k + 1) := by
    apply Nat.Coprime.pow_left
    show Nat.gcd 2 (2 * k + 1) = 1
    rw [Nat.gcd_rec, show (2 * k + 1) % 2 = 1 by omega]; rfl
  have hdvd : 2 ^ 53 ∣ (2 * k + 1) * d := ⟨n, by rw [h2, Nat.mul_comm]⟩
  have := Nat.le_of_dvd hd1 (hcop.dvd_of_dvd_mul_left hdvd)
  omega

/-- After the long division of finite operands, a zero remainder means `Q mod 4 ≠ 2`. -/
theorem quotient_mod4_of_exact {a b : BitVec 64} (h : specialCase a b = none)
    (hR : remainder (numer a b) (denom b) = 0#64) :
    (quotient (numer a b) (denom b)).toNat % 4 ≠ 2 := by
  obtain ⟨hD1, hD2, hN1, hN2⟩ := nd_bounds h
  obtain ⟨hQ, hR'⟩ := longDiv_eq _ _ hD1 hD2 hN1 hN2
  rw [hR] at hR'
  have hdm := Nat.div_add_mod ((numer a b).toNat * 2 ^ 54) (denom b).toNat
  rw [← hQ, ← hR'] at hdm
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at hdm
  exact mod4_of_exact (by omega) hD2 (by rw [Nat.mul_comm]; exact hdm)

/-- Two subnormal operands: the tie path (`discarded = halfway` and the remainder `0`,
stated as the bytecode tests them) is infeasible. -/
theorem no_tie_of_sub {a b : BitVec 64} (h : specialCase a b = none)
    (hA : expField a = 0#64) (hB : expField b = 0#64)
    (hr : remainder0 (numer a b) (denom b) =
      if denom b ≤ remainder0 (numer a b) (denom b) then denom b else 0#64)
    (ht : quotient (numer a b) (denom b) &&&
        (0xffffffffffffffff#64 <<< ((zext32 (rawShift (expo a b))).toNat % 64) ^^^
          0xffffffffffffffff#64) =
      1#64 <<< ((zext32 (rawShift (expo a b) + 0xffffffffffffffff#64)).toNat % 64)) :
    False := by
  rw [rawShift_of_sub h hA hB] at ht
  have hR : remainder (numer a b) (denom b) = 0#64 := by
    unfold remainder; rw [← hr]; exact BitVec.sub_self _
  have h3 : (quotient (numer a b) (denom b) &&& 3#64).toNat = 2 := by
    have e1 : (0xffffffffffffffff#64 <<< ((zext32 2#64).toNat % 64) ^^^ 0xffffffffffffffff#64)
      = 3#64 := by decide
    have e2 : 1#64 <<< ((zext32 (2#64 + 0xffffffffffffffff#64)).toNat % 64) = 2#64 := by decide
    rw [e1, e2] at ht
    rw [ht]; rfl
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h3
  exact quotient_mod4_of_exact h hR h3

end Builtins.Float.Divdf3
