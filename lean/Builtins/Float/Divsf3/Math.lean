import Builtins.Float.Divsf3.Tail
import Builtins.Float.Divsf3.Norm
import Builtins.Float.Extendsfdf2Math

/-!
# `__divsf3`, layer 2: the transcription is IEEE division (proved)

`divsf3Impl_eq`: for all argument registers `a`, `b`,
`divsf3Impl a b = (Binary32.div (f32Arg a) (f32Arg b)).setWidth 64`: the transcription of
`src/float/divsf3.rs` (`Builtins/Float/Divsf3/Impl.lean`) returns the model's correctly
rounded quotient of the low halves, bit for bit (its NaN is the model's `nanBits`),
zero-extended.

* **Finite nonzero operands** (`finite_core`): with the significands normalized to
  `N = ma·2^ua`, `D = mb·2^ub` in `[2^23, 2^24)` and the exponent registers
  `(Ea - 1)·2^23`, `(Eb - 1)·2^23` (`Ea = ea + 150 - ua`), `tail17` doubles `N` when
  `N < D` (`σ = 1`), and `tail18_eq` (`Tail.lean`) gives the rounding of
  `⌊N·2^σ·2^24 / D⌋` plus its sticky bit at `Ea - Eb + 126 - σ - 151`. That quotient is
  `⌊ma·2^k / mb⌋` with `k = ua + σ + 24 - ub` (`qst_scale`), at least `2^24`, so
  `roundRat32_of_quot` (`Round.lean`) turns it into the model's `roundRat`.
* **Normalization**: a normal operand is its own normalization (`ua = 0`); a subnormal
  one goes through `norm16` (`norm16_ok`, `Norm.lean`).
* **Special operands**: the tests on `|a| = ex a + sig a` and `|b|` (`toNat_abs`) select
  the model's result.
-/

set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divsf3

open Ieee754
open Builtins.Float (decodeSf_nan decodeSf_inf decodeSf_zero decodeSf_sub decodeSf_normal
  toNat_f32Arg)

/-- Scaling both operands of the quotient by powers of two. -/
theorem qst_scale (A B u v k : Nat) (h : v ≤ u + k) :
    qst (A * 2 ^ u) (B * 2 ^ v) k = qst A B (u + k - v) := by
  unfold qst
  have hs : A * 2 ^ u * 2 ^ k = A * 2 ^ (u + k - v) * 2 ^ v := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  have hp := Nat.two_pow_pos v
  rw [hs, Nat.mul_div_mul_right _ _ hp, Nat.mul_mod_mul_right]
  by_cases h0 : A * 2 ^ (u + k - v) % B = 0
  · rw [h0]; simp
  · rw [ite_eq_right h0, ite_eq_right (Nat.mul_ne_zero h0 (by omega))]

theorem quot_scale (A B u v k : Nat) (h : v ≤ u + k) :
    A * 2 ^ u * 2 ^ k / (B * 2 ^ v) = A * 2 ^ (u + k - v) / B := by
  have hs : A * 2 ^ u * 2 ^ k = A * 2 ^ (u + k - v) * 2 ^ v := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  rw [hs, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos v)]

/-- **The finite path.** Normalized significands and exponent registers give the model's
quotient. -/
theorem finite_core {a b sg xa xb n d : BitVec 64} {ma mb ua ub : Nat} {ea eb : Int}
    (hda : Binary32.decode (f32Arg a) = .finite (Binary32.sign (f32Arg a)) ma ea)
    (hdb : Binary32.decode (f32Arg b) = .finite (Binary32.sign (f32Arg b)) mb eb)
    (hsg : sg.toNat = Binary32.signBit (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)))
    (hn : n.toNat = ma * 2 ^ ua) (hn1 : 2 ^ 23 ≤ ma * 2 ^ ua) (hn2 : ma * 2 ^ ua < 2 ^ 24)
    (hd : d.toNat = mb * 2 ^ ub) (hd1 : 2 ^ 23 ≤ mb * 2 ^ ub) (hd2 : mb * 2 ^ ub < 2 ^ 24)
    (hxa : (xa.toNat : Int) = (ea + 150 - ua - 1) * 2 ^ 23 % 2 ^ 64)
    (hxb : (xb.toNat : Int) = (eb + 150 - ub - 1) * 2 ^ 23 % 2 ^ 64)
    (hEa1 : -22 ≤ ea + 150 - ua) (hEa2 : ea + 150 - ua ≤ 254)
    (hEb1 : -22 ≤ eb + 150 - ub) (hEb2 : eb + 150 - ub ≤ 254) (hub : ub ≤ 23) :
    tail17 xa xb sg n d = (Binary32.div (f32Arg a) (f32Arg b)).setWidth 64 := by
  have hmb : 0 < mb := by
    apply Nat.pos_of_ne_zero; rintro rfl; simp at hd1
  have hdiv : Binary32.div (f32Arg a) (f32Arg b) =
      Binary32.roundRat (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) ma mb (ea - eb) := by
    unfold Binary32.div; rw [hda, hdb]
  rw [hdiv]
  generalize (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b)) = s at hsg
  have hxa' := xa.isLt
  have hxb' := xb.isLt
  unfold tail17
  split
  · -- `N < D`: the dividend's significand doubled
    rename_i hlt
    rw [BitVec.lt_def, hn, hd] at hlt
    have he : ((xa - (xb + 0x800000#64) + 0x3f000000#64).toNat : Int) =
        ((ea + 150 - ua) - (eb + 150 - ub) + 125) * 2 ^ 23 % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [tail18_eq s hsg (N := ma * 2 ^ ua * 2 ^ 1) (D := mb * 2 ^ ub)
      (by rw [toNat_shl hn (by omega)]) hd hd1 hd2 (by omega) (by omega) he (by omega) (by omega)]
    rw [Nat.mul_assoc, ← Nat.pow_add, qst_scale _ _ _ _ _ (by omega)]
    rw [show ea + 150 - ↑ua - (eb + 150 - ↑ub) + 125 - 151 =
      (ea - eb) - ((ua + 1 + 24 - ub : Nat) : Int) - 1 by omega]
    rw [roundRat32_of_quot s ma mb _ (ea - eb) hmb (Or.inl ?_)]
    -- the quotient has 25 bits
    rw [← quot_scale ma mb (ua + 1) ub 24 (by omega)]
    apply (Nat.le_div_iff_mul_le (by omega)).2
    rw [show ma * 2 ^ (ua + 1) = ma * 2 ^ ua * 2 by rw [Nat.pow_succ, Nat.mul_assoc],
      Nat.mul_comm (2 ^ 24) (mb * 2 ^ ub)]
    exact Nat.mul_le_mul_right _ (by omega)
  · -- `N ≥ D`
    rename_i hlt
    rw [BitVec.lt_def, hn, hd] at hlt
    have he : ((xa - xb + 0x3f000000#64).toNat : Int) =
        ((ea + 150 - ua) - (eb + 150 - ub) + 126) * 2 ^ 23 % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [tail18_eq s hsg (N := ma * 2 ^ ua) (D := mb * 2 ^ ub)
      hn hd hd1 hd2 (by omega) (by omega) he (by omega) (by omega)]
    rw [qst_scale _ _ _ _ _ (by omega)]
    rw [show ea + 150 - ↑ua - (eb + 150 - ↑ub) + 126 - 151 =
      (ea - eb) - ((ua + 24 - ub : Nat) : Int) - 1 by omega]
    rw [roundRat32_of_quot s ma mb _ (ea - eb) hmb (Or.inl ?_)]
    rw [← quot_scale ma mb ua ub 24 (by omega)]
    apply (Nat.le_div_iff_mul_le (by omega)).2
    rw [Nat.mul_comm (2 ^ 24) (mb * 2 ^ ub)]
    exact Nat.mul_le_mul_right _ (by omega)

/-! ## The operands -/

/-- The magnitude of the f32 in the low half. -/
theorem f32Arg_mag (x : BitVec 64) : (f32Arg x).toNat % 2 ^ 31 = x.toNat % 2 ^ 31 := by
  rw [toNat_f32Arg, Nat.mod_mod_of_dvd _ (by decide)]

theorem abs_eq (x : BitVec 64) : ex x + sig x = BitVec.ofNat 64 (x.toNat % 2 ^ 31) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_abs, BitVec.toNat_ofNat]
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos 31)
  omega

/-- A normal operand: the fast path's test, on the magnitude. -/
theorem ex_le_iff (x : BitVec 64) :
    ¬ 0x7effffff#64 < ex x ↔ 2 ^ 23 ≤ x.toNat % 2 ^ 31 ∧ x.toNat % 2 ^ 31 < 0x7f800000 := by
  have h := toNat_ex x
  have := Nat.mod_lt x.toNat (Nat.two_pow_pos 31)
  have h8 : x.toNat % 2 ^ 31 / 2 ^ 23 < 2 ^ 8 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 this
  have hd := Nat.div_add_mod (x.toNat % 2 ^ 31) (2 ^ 23)
  have hm := Nat.mod_lt (x.toNat % 2 ^ 31) (Nat.two_pow_pos 23)
  rw [BitVec.lt_def]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  constructor
  · intro h1; omega
  · intro h1; omega

theorem lt_ofNat_iff {x c : Nat} (hx : x < 2 ^ 31) (hc : c < 2 ^ 31) :
    BitVec.ofNat 64 c < BitVec.ofNat 64 x ↔ c < x := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem ofNat_lt_iff {x c : Nat} (hx : x < 2 ^ 31) (hc : c < 2 ^ 31) :
    BitVec.ofNat 64 x < BitVec.ofNat 64 c ↔ x < c := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem ofNat_eq_zero_iff {x : Nat} (hx : x < 2 ^ 31) : BitVec.ofNat 64 x = 0#64 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  · intro h; rw [h]

theorem ofNat_eq_iff {x c : Nat} (hx : x < 2 ^ 31) (hc : c < 2 ^ 31) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 c ↔ x = c := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
  · intro h; rw [h]

/-- The special-operand test: `|x| - 1 ≥ ∞ - 1` (wrapping), i.e. `|x|` zero, infinite or
NaN. -/
theorem spec_iff {x : Nat} (hx : x < 2 ^ 31) :
    BitVec.ofNat 64 x + 0xffffffff80800000#64 < 0xffffffff80800001#64 ↔
      (x = 0 ∨ 0x7f800000 ≤ x) := by
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at *
  omega

theorem setWidth_eq {v : BitVec 64} {r : Binary32.Bits} (h : v.toNat = r.toNat) :
    v = r.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq; rw [h, toNat_setWidth32]

theorem toNat_infBits (s : Bool) : (Binary32.infBits s).toNat = Binary32.signBit s + 0x7f800000 := by
  unfold Binary32.infBits; rw [BitVec.toNat_ofNat]
  cases s <;> simp [Binary32.signBit]

theorem toNat_zeroBits (s : Bool) : (Binary32.zeroBits s).toNat = Binary32.signBit s := by
  unfold Binary32.zeroBits; rw [BitVec.toNat_ofNat]
  cases s <;> simp [Binary32.signBit]

/-! ## The special operands -/

/-- The classes of an f32 operand, by its magnitude. -/
theorem decode_cases32 (x : BitVec 64) :
    (0x7f800000 < x.toNat % 2 ^ 31 ∧ Binary32.decode (f32Arg x) = .nan) ∨
    (x.toNat % 2 ^ 31 = 0x7f800000 ∧
      Binary32.decode (f32Arg x) = .inf (Binary32.sign (f32Arg x))) ∨
    (x.toNat % 2 ^ 31 = 0 ∧ Binary32.decode (f32Arg x) = .zero (Binary32.sign (f32Arg x))) ∨
    (0 < x.toNat % 2 ^ 31 ∧ x.toNat % 2 ^ 31 < 0x7f800000 ∧
      ∃ m e, Binary32.decode (f32Arg x) = .finite (Binary32.sign (f32Arg x)) m e) := by
  have hm := f32Arg_mag x
  rcases Nat.lt_or_ge 0x7f800000 (x.toNat % 2 ^ 31) with h | h
  · exact Or.inl ⟨h, decodeSf_nan _ (by omega)⟩
  rcases Nat.eq_or_lt_of_le h with h | h
  · exact Or.inr (Or.inl ⟨h, decodeSf_inf _ (by omega)⟩)
  rcases Nat.eq_zero_or_pos (x.toNat % 2 ^ 31) with h0 | h0
  · exact Or.inr (Or.inr (Or.inl ⟨h0, decodeSf_zero _ (by omega)⟩))
  refine Or.inr (Or.inr (Or.inr ⟨h0, h, ?_⟩))
  rcases Nat.lt_or_ge (x.toNat % 2 ^ 31) (2 ^ 23) with h1 | h1
  · exact ⟨_, _, decodeSf_sub _ (by omega) (by omega)⟩
  · exact ⟨_, _, decodeSf_normal _ (by omega) (by omega)⟩

/-- A zero, infinite or NaN operand: the bytecode's results are the model's. -/
theorem special_eq (a b : BitVec 64)
    (hs : a.toNat % 2 ^ 31 = 0 ∨ 0x7f800000 ≤ a.toNat % 2 ^ 31 ∨
      b.toNat % 2 ^ 31 = 0 ∨ 0x7f800000 ≤ b.toNat % 2 ^ 31) :
    special (BitVec.ofNat 64 (a.toNat % 2 ^ 31)) (BitVec.ofNat 64 (b.toNat % 2 ^ 31)) (sgn a b) =
      (Binary32.div (f32Arg a) (f32Arg b)).setWidth 64 := by
  have hA := Nat.mod_lt a.toNat (Nat.two_pow_pos 31)
  have hB := Nat.mod_lt b.toNat (Nat.two_pow_pos 31)
  have hma := f32Arg_mag a
  have hmb := f32Arg_mag b
  have hsg := toNat_sgn a b
  have hsb := signBit_le (Binary32.sign (f32Arg a) ^^ Binary32.sign (f32Arg b))
  rcases decode_cases32 a with ⟨hA1, hda⟩ | ⟨hA1, hda⟩ | ⟨hA1, hda⟩ | ⟨hA1, hA2, ma, ea, hda⟩ <;>
  rcases decode_cases32 b with ⟨hB1, hdb⟩ | ⟨hB1, hdb⟩ | ⟨hB1, hdb⟩ | ⟨hB1, hB2, mb, eb, hdb⟩
  all_goals first
    | (exfalso; omega)
    | (simp only [Binary32.div, hda, hdb]
       unfold special
       simp only [spec_iff hA, spec_iff hB, lt_ofNat_iff hA (show 0x7f800000 < 2 ^ 31 by decide),
         lt_ofNat_iff hB (show 0x7f800000 < 2 ^ 31 by decide),
         ofNat_eq_iff hA (show 0x7f800000 < 2 ^ 31 by decide),
         ofNat_eq_iff hB (show 0x7f800000 < 2 ^ 31 by decide),
         ofNat_eq_zero_iff hA, ofNat_eq_zero_iff hB, ne_eq]
       simp (disch := omega) only [ite_eq_left, ite_eq_right]
       first
         | (apply setWidth_eq; rw [hsg, toNat_zeroBits]; done)
         | (apply setWidth_eq
            rw [BitVec.or_comm, toNat_or_sg _ _ _ (by decide) hsg, toNat_infBits]
            simp only [BitVec.toNat_ofNat]; omega)
         | decide
         | (apply setWidth_eq
            rw [BitVec.or_comm, toNat_or_sg _ _ _ (by decide) hsg, toNat_infBits]
            simp only [BitVec.toNat_ofNat]; omega))

/-! ## Finite operands -/

/-- A normal operand: its decoding and its fields. -/
theorem normal_facts (x : BitVec 64) (h1 : 2 ^ 23 ≤ x.toNat % 2 ^ 31)
    (h2 : x.toNat % 2 ^ 31 < 0x7f800000) :
    Binary32.decode (f32Arg x) = .finite (Binary32.sign (f32Arg x))
      (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23)
      ((x.toNat % 2 ^ 31 / 2 ^ 23 : Nat) - 150) ∧
    (sig x).toNat = (2 ^ 23 + x.toNat % 2 ^ 31 % 2 ^ 23) * 2 ^ 0 ∧
    ((ex x).toNat : Int) =
      ((((x.toNat % 2 ^ 31 / 2 ^ 23 : Nat) : Int) - 150) + 150 - ((0 : Nat) : Int) - 1) * 2 ^ 23 % 2 ^ 64 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [decodeSf_normal (f32Arg x) (by rw [f32Arg_mag]; exact h1) (by rw [f32Arg_mag]; exact h2),
      f32Arg_mag]
  · rw [toNat_sig, Nat.pow_zero, Nat.mul_one, Nat.mod_mod_of_dvd _ (by decide)]; omega
  · rw [toNat_ex]; congr 1; omega

/-- The rest of the cold path once `a` is normalized: `b` normal or normalized here. -/
theorem restB_eq (a b : BitVec 64) {xa n : BitVec 64} {ma ua : Nat} {ea : Int}
    (hda : Binary32.decode (f32Arg a) = .finite (Binary32.sign (f32Arg a)) ma ea)
    (hn : n.toNat = ma * 2 ^ ua) (hn1 : 2 ^ 23 ≤ ma * 2 ^ ua) (hn2 : ma * 2 ^ ua < 2 ^ 24)
    (hxa : (xa.toNat : Int) = (ea + 150 - ua - 1) * 2 ^ 23 % 2 ^ 64)
    (hEa1 : -22 ≤ ea + 150 - ua) (hEa2 : ea + 150 - ua ≤ 254)
    (hB1 : 0 < b.toNat % 2 ^ 31) (hB2 : b.toNat % 2 ^ 31 < 0x7f800000) :
    restB xa n (ex b) (sig b) (BitVec.ofNat 64 (b.toNat % 2 ^ 31)) (sgn a b) =
      (Binary32.div (f32Arg a) (f32Arg b)).setWidth 64 := by
  have hB := Nat.mod_lt b.toNat (Nat.two_pow_pos 31)
  have hsg := toNat_sgn a b
  unfold restB
  split
  · -- `b` subnormal
    rename_i hsub
    rw [ofNat_lt_iff hB (show 0x800000 < 2 ^ 31 by decide)] at hsub
    have hdb := decodeSf_sub (f32Arg b) (by rw [f32Arg_mag]; exact hB1)
      (by rw [f32Arg_mag]; exact hsub)
    rw [f32Arg_mag] at hdb
    obtain ⟨k, h1, h2, h3, h4⟩ := norm16_ok (m := BitVec.ofNat 64 (b.toNat % 2 ^ 31))
      (M := b.toNat % 2 ^ 31) (by rw [BitVec.toNat_ofNat]; omega) hB1 (by omega)
    rw [h1] at h2 h3
    have hk : k ≤ 23 := by
      have : 2 ^ k < 2 ^ 24 := by
        have := Nat.mul_le_mul_right (2 ^ k) hB1; omega
      exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 this)
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h2; omega
      · exact h
    exact finite_core hda hdb hsg hn hn1 hn2 h1 h2 h3 hxa (by rw [h4]; congr 1; omega)
      hEa1 hEa2 (by omega) (by omega) hk
  · -- `b` normal
    rename_i hsub
    rw [ofNat_lt_iff hB (show 0x800000 < 2 ^ 31 by decide)] at hsub
    obtain ⟨hdb, hd, hxb⟩ := normal_facts b (by omega) hB2
    have := Nat.mod_lt (b.toNat % 2 ^ 31) (Nat.two_pow_pos 23)
    have h8 : b.toNat % 2 ^ 31 / 2 ^ 23 < 2 ^ 8 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 hB
    exact finite_core hda hdb hsg hn hn1 hn2 hd (by rw [Nat.pow_zero, Nat.mul_one]; omega)
      (by rw [Nat.pow_zero, Nat.mul_one]; omega) hxa hxb hEa1 hEa2
      (by have := Nat.div_pos (show 2 ^ 23 ≤ b.toNat % 2 ^ 31 by omega) (Nat.two_pow_pos 23)
          omega)
      (by have : b.toNat % 2 ^ 31 / 2 ^ 23 < 255 :=
            (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by simp only [Nat.reducePow] at *; omega)
          omega) (by omega)

/-- **Layer 2 of `__divsf3`.** The transcription is the model's division of the low
halves, zero-extended, bit for bit (NaN included). -/
theorem divsf3Impl_eq (a b : BitVec 64) :
    divsf3Impl a b = (Binary32.div (f32Arg a) (f32Arg b)).setWidth 64 := by
  have hA := Nat.mod_lt a.toNat (Nat.two_pow_pos 31)
  have hB := Nat.mod_lt b.toNat (Nat.two_pow_pos 31)
  unfold divsf3Impl
  split
  · -- a zero, subnormal, infinite or NaN operand
    rename_i hc
    have hc' : ¬ (2 ^ 23 ≤ a.toNat % 2 ^ 31 ∧ a.toNat % 2 ^ 31 < 0x7f800000) ∨
        ¬ (2 ^ 23 ≤ b.toNat % 2 ^ 31 ∧ b.toNat % 2 ^ 31 < 0x7f800000) := by
      rcases hc with h | h
      · exact Or.inl (fun h' => (ex_le_iff a).2 h' h)
      · exact Or.inr (fun h' => (ex_le_iff b).2 h' h)
    unfold cold restA
    simp only
    rw [abs_eq a, abs_eq b]
    split
    · rename_i hsp
      rw [spec_iff hA, spec_iff hB] at hsp
      exact special_eq a b (by omega)
    · rename_i hsp
      rw [spec_iff hA, spec_iff hB] at hsp
      split
      · -- `a` subnormal
        rename_i hsub
        rw [ofNat_lt_iff hA (show 0x800000 < 2 ^ 31 by decide)] at hsub
        have hda := decodeSf_sub (f32Arg a) (by rw [f32Arg_mag]; omega)
          (by rw [f32Arg_mag]; exact hsub)
        rw [f32Arg_mag] at hda
        obtain ⟨k, h1, h2, h3, h4⟩ := norm16_ok (m := BitVec.ofNat 64 (a.toNat % 2 ^ 31))
          (M := a.toNat % 2 ^ 31) (by rw [BitVec.toNat_ofNat]; omega) (by omega) (by omega)
        rw [h1] at h2 h3
        have hk : k ≤ 23 := by
          have : 2 ^ k < 2 ^ 24 := by
            have := Nat.mul_le_mul_right (2 ^ k) (show 1 ≤ a.toNat % 2 ^ 31 by omega); omega
          exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 this)
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; simp at h2; omega
          · exact h
        exact restB_eq a b hda h1 h2 h3 (by rw [h4]; congr 1; omega) (by omega) (by omega)
          (by omega) (by omega)
      · -- `a` normal (so `b` is subnormal)
        rename_i hsub
        rw [ofNat_lt_iff hA (show 0x800000 < 2 ^ 31 by decide)] at hsub
        obtain ⟨hda, hn, hxa⟩ := normal_facts a (by omega) (by omega)
        have := Nat.mod_lt (a.toNat % 2 ^ 31) (Nat.two_pow_pos 23)
        exact restB_eq a b hda hn (by rw [Nat.pow_zero, Nat.mul_one]; omega)
          (by rw [Nat.pow_zero, Nat.mul_one]; omega) hxa
          (by have := Nat.div_pos (show 2 ^ 23 ≤ a.toNat % 2 ^ 31 by omega) (Nat.two_pow_pos 23)
              omega)
          (by have : a.toNat % 2 ^ 31 / 2 ^ 23 < 255 :=
                (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by simp only [Nat.reducePow] at *; omega)
              omega) (by omega) (by omega)
  · -- both normal
    rename_i hc
    have ha : ¬ 0x7effffff#64 < ex a := fun h => hc (Or.inl h)
    have hb : ¬ 0x7effffff#64 < ex b := fun h => hc (Or.inr h)
    rw [ex_le_iff] at ha hb
    obtain ⟨hda, hn, hxa⟩ := normal_facts a ha.1 ha.2
    obtain ⟨hdb, hd, hxb⟩ := normal_facts b hb.1 hb.2
    have := Nat.mod_lt (a.toNat % 2 ^ 31) (Nat.two_pow_pos 23)
    have := Nat.mod_lt (b.toNat % 2 ^ 31) (Nat.two_pow_pos 23)
    have ha8 : a.toNat % 2 ^ 31 / 2 ^ 23 < 255 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by simp only [Nat.reducePow] at *; omega)
    have hb8 : b.toNat % 2 ^ 31 / 2 ^ 23 < 255 :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by simp only [Nat.reducePow] at *; omega)
    have ha1 := Nat.div_pos ha.1 (Nat.two_pow_pos 23)
    have hb1 := Nat.div_pos hb.1 (Nat.two_pow_pos 23)
    exact finite_core hda hdb (toNat_sgn a b) hn (by rw [Nat.pow_zero, Nat.mul_one]; omega)
      (by rw [Nat.pow_zero, Nat.mul_one]; omega) hd (by rw [Nat.pow_zero, Nat.mul_one]; omega)
      (by rw [Nat.pow_zero, Nat.mul_one]; omega) hxa hxb (by omega) (by omega) (by omega)
      (by omega) (by omega)

end Builtins.Float.Divsf3
