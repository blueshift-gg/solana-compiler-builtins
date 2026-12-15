import Builtins.Float.Cbrt.Steps

/-!
# `cbrt`: the last stage in numbers

From `A = ⌊∛N⌋` in `[2^24, 2^25)` and its remainder `R = N - A³` (`cbrt64_A`):

* `cbrt64_P`: the bytecode's `P = (R / A + 3A² - 4) >> 17` is the `P` of `Cbrt64Q`, nonzero;
* `cbrt64_tail2`: `cbrtTail2 top R P A A²` is `top + F` with `F` the integer nearest
  `∛(N·2^84)`, `(2F - 1)³ < N·2^87 < (2F + 1)³`: `B = (R·2^12) / P` puts `A·2^29 + B` at
  `X = ⌊∛(N·2^87)⌋` or one above (`cbrt64_upper`, `cbrt64_lower`), every `c` and `d` is its
  number (no wrap-around but `c3`, exact mod `2^64` as a signed number), so the sign of
  `c3 - d3` is that of `N·2^87 - G³` (`cbrt64_sign_identity`, `cbrt64_chain`), and
  `cbrt64_pick` gives `F`.
-/

namespace Builtins.Float

open Ieee754.Binary64 (icbrt)

-- `omega` needs a deep recursion on the large coefficients here.
set_option maxRecDepth 1000000

theorem cbrt64_mask29 (a : Nat) : a &&& 536870911 = a % 536870912 :=
  Nat.and_two_pow_sub_one_eq_mod a 29

theorem cbrt64_or1 (a : Nat) : a ||| 1 = 2 * (a / 2) + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  rcases i with _ | i
  · simp only [Nat.testBit_zero, decide_true, Bool.or_true]
    exact (decide_eq_true (by omega)).symm
  · rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    simp only [show ¬ (0 = i + 1) by omega, decide_false, Bool.or_false]
    rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * (a / 2) + 1) / 2 = a / 2 by omega]

theorem cbrt64_add_toNat {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y)
    (h : x + y < 18446744073709551616) : (a + b).toNat = x + y := by
  rw [BitVec.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h

theorem cbrt64_mul_toNat {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y)
    (h : x * y < 18446744073709551616) : (a * b).toNat = x * y := by
  rw [BitVec.toNat_mul, ha, hb]; exact Nat.mod_eq_of_lt h

theorem cbrt64_lit_toNat (n : Nat) (h : n < 18446744073709551616) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- A carry `⌈x / 2^29⌉` as the bytecode adds `2^29 - 1` and shifts. -/
theorem cbrt64_carry {a : BitVec 64} {x : Nat} (ha : a.toNat = x) (h : x + 536870911 < 18446744073709551616) :
    (a + 0x1fffffff#64) >>> 29 = BitVec.ofNat 64 ((x + 536870911) / 536870912) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, cbrt64_add_toNat ha (cbrt64_lit_toNat 536870911 (by decide)) h,
    Nat.shiftRight_eq_div_pow, cbrt64_lit_toNat _ (by omega)]

theorem cbrt64_finish (tn H : Nat) (c : Prop) [Decidable c] (_htn : tn < 2 ^ 64) (hH1 : 1 ≤ H)
    (hH2 : H < 2 ^ 63) :
    ((tn + H) % 2 ^ 64 + (if c then 2 ^ 64 - 1 else 0)) % 2 ^ 64 =
      (tn + (if c then H - 1 else H)) % 2 ^ 64 := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

theorem cbrt64_odd_cube {n : Nat} (h : n % 2 = 1) : n * n * n % 2 = 1 := by
  rw [Nat.mul_mod, Nat.mul_mod n, h]

theorem cbrt64_even_W (N : Nat) : N * (536870912 * 536870912 * 536870912) % 2 = 0 := by
  rw [Nat.mul_mod]; simp

/-- `P`: the bytecode's divisor is `(3A² + R / A - 4) / 2^17`, positive. -/
theorem cbrt64_P (A R : BitVec 64) {X Rn : Nat} (hA : A.toNat = X) (hR : R.toNat = Rn)
    (hX1 : 16777216 ≤ X) (hX2 : X < 33554432) (hRn : Rn ≤ 3 * (X * X) + 3 * X) :
    ((R / A + A * A * 3#64 + 0xfffffffffffffffc#64) >>> 17).toNat =
      (3 * (X * X) + Rn / X - 4) / 131072 ∧ 0 < (3 * (X * X) + Rn / X - 4) / 131072 := by
  have hXX : X * X < 33554432 * 33554432 := Nat.mul_lt_mul_of_lt_of_lt hX2 hX2
  have hXX' : 16777216 * 16777216 ≤ X * X := Nat.mul_le_mul hX1 hX1
  have hq : Rn / X ≤ Rn := Nat.div_le_self _ _
  have e1 : (A * A).toNat = X * X := by
    rw [BitVec.toNat_mul, hA]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (A * A * 3#64).toNat = X * X * 3 := by
    rw [BitVec.toNat_mul, e1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (R / A).toNat = Rn / X := by rw [BitVec.toNat_udiv, hR, hA]
  have e4 : (R / A + A * A * 3#64).toNat = Rn / X + X * X * 3 := by
    rw [BitVec.toNat_add, e3, e2]; exact Nat.mod_eq_of_lt (by omega)
  have e5 : (R / A + A * A * 3#64 + 0xfffffffffffffffc#64).toNat = 3 * (X * X) + Rn / X - 4 := by
    rw [BitVec.toNat_add, e4, BitVec.toNat_ofNat]
    generalize Rn / X = Q at *
    generalize X * X = XX at *
    omega
  rw [BitVec.toNat_ushiftRight, e5, Nat.shiftRight_eq_div_pow]
  refine ⟨rfl, Nat.div_pos ?_ (by decide)⟩
  generalize Rn / X = Q at *
  generalize X * X = XX at *
  omega

/-- `z = A·2^29 + B` is `X = ⌊∛W⌋` or one more (`W = N·2^87`, `N = A³ + R`). -/
theorem cbrt64_z {X Rn Q P B : Nat} (h : Cbrt64Q X Rn Q P B) :
    icbrt ((X * X * X + Rn) * (536870912 * 536870912 * 536870912)) ≤ X * 536870912 + B ∧
      X * 536870912 + B ≤ icbrt ((X * X * X + Rn) * (536870912 * 536870912 * 536870912)) + 1 := by
  obtain ⟨c1, c2⟩ := cbrt_icbrt_spec ((X * X * X + Rn) * (536870912 * 536870912 * 536870912))
  generalize icbrt ((X * X * X + Rn) * (536870912 * 536870912 * 536870912)) = Xb at c1 c2
  have up := cbrt64_upper h
  constructor
  · exact Nat.le_of_lt_succ (cbrt_lt_of_cube_lt (Nat.lt_of_le_of_lt c1 up))
  · by_cases hB : 1 ≤ B
    · have lo := cbrt64_lower h hB
      have : X * 536870912 + (B - 1) < Xb + 1 := cbrt_lt_of_cube_lt (Nat.lt_of_le_of_lt lo c2)
      omega
    · have hB0 : B = 0 := by omega
      subst hB0
      have : X * 536870912 * (X * 536870912) * (X * 536870912) ≤
          (X * X * X + Rn) * (536870912 * 536870912 * 536870912) := by
        rw [cbrt64_cube_scale X 536870912, Nat.mul_comm (X * X * X + Rn)]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      have : X * 536870912 < Xb + 1 := cbrt_lt_of_cube_lt (Nat.lt_of_le_of_lt this c2)
      omega

/-- The sign of `N·2^87 - G³` from the bytecode's pieces (`G = A·2^29 + t`, `t` odd,
`A² = ah·2^29 + al`, `t² = th·2^29 + tl`): it is never zero, and it is negative iff
`c3 < d3`. -/
theorem cbrt64_sign (X Rn t ah al th tl : Nat) (ha : X * X = ah * 536870912 + al)
    (htt : t * t = th * 536870912 + tl) (ht : t % 2 = 1) :
    ((X * X * X + Rn) * (536870912 * 536870912 * 536870912) <
        (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t) ↔
      (Rn : Int) - 3 * t * ah < (((((al * t + X * th) * 3) + ((th * t + X * tl * 3) +
        (t * tl + 536870911) / 536870912 + 536870911) / 536870912 + 536870911) / 536870912 : Nat) : Int)) := by
  have id := cbrt64_sign_identity X t Rn ah al th tl (by cbrt64_cast ha) (by cbrt64_cast htt)
  have ch := cbrt64_chain ((Rn : Int) - 3 * t * ah) ((al * t + X * th) * 3) (th * t + X * tl * 3)
    (t * tl)
  have e : (536870912 : Int) * (536870912 * (536870912 * ((Rn : Int) - 3 * t * ah) -
      (((al * t + X * th) * 3 : Nat) : Int)) - ((th * t + X * tl * 3 : Nat) : Int)) -
        ((t * tl : Nat) : Int) =
      536870912 * (536870912 * (536870912 * ((Rn : Int) - 3 * t * ah) - 3 * (t * al + X * th)) -
        (3 * X * tl + t * th)) - t * tl := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]; grind
  rw [e, ← id] at ch
  -- `W ≠ G³`: an odd cube
  have hodd : (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t) % 2 = 1 := by
    rw [Nat.mul_mod, Nat.mul_mod (X * 536870912 + t), show (X * 536870912 + t) % 2 = 1 by omega]
  have heven : (X * X * X + Rn) * (536870912 * 536870912 * 536870912) % 2 = 0 := by
    rw [Nat.mul_mod]; simp
  have hne : ¬ ((X * X * X + Rn) * (536870912 * 536870912 * 536870912) =
      (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t)) := by
    intro h; rw [h] at heven; omega
  have hne' : ¬ (((X : Int) * X * X + Rn) * (536870912 * 536870912 * 536870912) =
      (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t)) := by
    intro h; apply hne
    apply Int.ofNat_inj.1
    simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]; exact h
  rw [← Int.ofNat_lt]
  simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]
  constructor
  · intro hlt
    have : ¬ (0 ≤ ((X : Int) * X * X + Rn) * (536870912 * 536870912 * 536870912) -
        (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t)) := by omega
    rw [ch] at this; omega
  · intro hlt
    have : ¬ (0 ≤ ((X : Int) * X * X + Rn) * (536870912 * 536870912 * 536870912) -
        (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t)) := by rw [ch]; omega
    omega

/-- The sign mask of `c3 - d3`, from the residues: `c3 = R - 3P'` (`P' = t·ah`) mod `2^64`. -/
theorem cbrt64_over (Rn P' d3 : Nat) (hR : Rn < 4503599627370496) (hP : P' < 4503599627370496)
    (hd : d3 < 4294967296) :
    (if 2 ^ 63 ≤ (2 ^ 64 - d3 % 2 ^ 64 + ((P' * 18446744073709551613) % 2 ^ 64 + Rn) % 2 ^ 64) % 2 ^ 64
      then 2 ^ 64 - 1 else 0) = if (Rn : Int) - 3 * P' < d3 then 2 ^ 64 - 1 else 0 := by
  simp only [Nat.reducePow]
  by_cases h : (Rn : Int) - 3 * P' < d3
  · rw [ite_eq_left_iff.2 (fun h' => absurd h h'), ite_eq_left_iff.2 (fun h' => absurd (by omega) h')]
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h), ite_eq_right_iff.2 (fun h' => absurd h' (by omega))]

set_option maxHeartbeats 1000000 in
/-- The last stage: `cbrtTail2 top R P A A²` is `top + F` (mod `2^64`), `F` the integer
nearest `∛(N·2^84)` (`N = A³ + R`): `(2F - 1)³ < N·2^87 < (2F + 1)³`. -/
theorem cbrt64_tail2 (top R P A : BitVec 64) {X Rn : Nat} (hA : A.toNat = X) (hR : R.toNat = Rn)
    (hX1 : 16777216 ≤ X) (hX2 : X < 33554432) (hRn : Rn ≤ 3 * (X * X) + 3 * X)
    (hP : P.toNat = (3 * (X * X) + Rn / X - 4) / 131072) :
    ∃ F : Nat, (2 * F - 1) * (2 * F - 1) * (2 * F - 1) <
        (X * X * X + Rn) * (536870912 * 536870912 * 536870912) ∧
      (X * X * X + Rn) * (536870912 * 536870912 * 536870912) <
        (2 * F - 1 + 2) * (2 * F - 1 + 2) * (2 * F - 1 + 2) ∧ 1 ≤ F ∧
      (cbrtTail2 top R P A (A * A)).toNat = (top.toNat + F) % 2 ^ 64 := by
  have hq : Cbrt64Q X Rn (Rn / X) ((3 * (X * X) + Rn / X - 4) / 131072)
      (Rn * 4096 / ((3 * (X * X) + Rn / X - 4) / 131072)) := ⟨hX1, hX2, hRn, rfl, rfl, rfl⟩
  have hP0 := cbrt64_P_pos hq
  have hBle := cbrt64_B_le hq
  generalize hPd : (3 * (X * X) + Rn / X - 4) / 131072 = Pn at hP hP0 hq hBle
  generalize hBd : Rn * 4096 / Pn = B at hBle hq
  have hXX : X * X < 33554432 * 33554432 := Nat.mul_lt_mul_of_lt_of_lt hX2 hX2
  have hRn52 : Rn < 4503599627370496 := by omega
  -- `t = B | 1`
  have hBv : ((R <<< 12) / P).toNat = B := by
    rw [BitVec.toNat_udiv, BitVec.toNat_shiftLeft, hR, hP, Nat.shiftLeft_eq, ← hBd]
    congr 1; simp only [Nat.reducePow]; omega
  unfold cbrtTail2
  dsimp only
  generalize hTd : ((R <<< 12) / P) ||| 1#64 = T
  have hT : T.toNat = 2 * (B / 2) + 1 := by
    rw [← hTd, BitVec.toNat_or, hBv, BitVec.toNat_ofNat]; exact cbrt64_or1 B
  generalize htd : 2 * (B / 2) + 1 = t at hT
  have ht1 : t ≤ 536870912 + 129 := by omega
  have hto : t % 2 = 1 := by omega
  have htt : t * t ≤ (536870912 + 129) * (536870912 + 129) := Nat.mul_le_mul ht1 ht1
  -- the pieces
  have eTT : (T * T).toNat = t * t := by
    rw [BitVec.toNat_mul, hT]; exact Nat.mod_eq_of_lt (by omega)
  have etl : (T * T &&& 0x1fffffff#64).toNat = t * t % 536870912 := by
    rw [BitVec.toNat_and, eTT, BitVec.toNat_ofNat]; exact cbrt64_mask29 _
  have eth : ((T * T) >>> 29).toNat = t * t / 536870912 := by
    rw [BitVec.toNat_ushiftRight, eTT, Nat.shiftRight_eq_div_pow]
  have eA2 : (A * A).toNat = X * X := by
    rw [BitVec.toNat_mul, hA]; exact Nat.mod_eq_of_lt (by omega)
  have eal : (A * A &&& 0x1fffffff#64).toNat = X * X % 536870912 := by
    rw [BitVec.toNat_and, eA2, BitVec.toNat_ofNat]; exact cbrt64_mask29 _
  have eah : ((A * A) >>> 29).toNat = X * X / 536870912 := by
    rw [BitVec.toNat_ushiftRight, eA2, Nat.shiftRight_eq_div_pow]
  have htt' : t * t = t * t / 536870912 * 536870912 + t * t % 536870912 := by
    have := Nat.div_add_mod (t * t) 536870912; rw [Nat.mul_comm] at this; omega
  have hXX' : X * X = X * X / 536870912 * 536870912 + X * X % 536870912 := by
    have := Nat.div_add_mod (X * X) 536870912; rw [Nat.mul_comm] at this; omega
  have htl : t * t % 536870912 < 536870912 := Nat.mod_lt _ (by decide)
  have hal : X * X % 536870912 < 536870912 := Nat.mod_lt _ (by decide)
  have hth : t * t / 536870912 ≤ 536871200 := by
    apply Nat.le_of_lt_succ; apply Nat.div_lt_of_lt_mul; omega
  have hah : X * X / 536870912 < 2097152 := by
    apply Nat.div_lt_of_lt_mul; omega
  generalize t * t % 536870912 = tl at etl htt' htl
  generalize t * t / 536870912 = th at eth htt' hth
  generalize X * X % 536870912 = al at eal hXX' hal
  generalize X * X / 536870912 = ah at eah hXX' hah
  -- the carries
  have a0 : tl * t ≤ 536870912 * (536870912 + 129) := Nat.mul_le_mul (by omega) ht1
  have e1 : ((T * T &&& 0x1fffffff#64) * T + 0x1fffffff#64) >>> 29 =
      BitVec.ofNat 64 ((tl * t + 536870911) / 536870912) :=
    cbrt64_carry (cbrt64_mul_toNat etl hT (by omega)) (by omega)
  rw [e1]
  generalize hd1 : (tl * t + 536870911) / 536870912 = d1 at *
  have hd1' : d1 < 1073741824 := by omega
  have a1 : th * t ≤ 536871200 * (536870912 + 129) := Nat.mul_le_mul hth ht1
  have a2 : tl * X ≤ 536870912 * 33554432 := Nat.mul_le_mul (by omega) (by omega)
  have e2 : (((T * T) >>> 29) * T + BitVec.ofNat 64 d1 + (T * T &&& 0x1fffffff#64) * A * 3#64 +
      0x1fffffff#64) >>> 29 =
      BitVec.ofNat 64 ((th * t + d1 + tl * X * 3 + 536870911) / 536870912) :=
    cbrt64_carry (cbrt64_add_toNat (cbrt64_add_toNat (cbrt64_mul_toNat eth hT (by omega))
      (cbrt64_lit_toNat d1 (by omega)) (by omega))
      (cbrt64_mul_toNat (cbrt64_mul_toNat etl hA (by omega)) (cbrt64_lit_toNat 3 (by decide))
        (by omega)) (by omega)) (by omega)
  rw [e2]
  generalize hd2 : (th * t + d1 + tl * X * 3 + 536870911) / 536870912 = d2 at *
  have hd2' : d2 < 2147483648 := by omega
  have a3 : al * t ≤ 536870912 * (536870912 + 129) := Nat.mul_le_mul (by omega) ht1
  have a4 : X * th ≤ 33554432 * 536871200 := Nat.mul_le_mul (by omega) hth
  have e3 : (BitVec.ofNat 64 d2 + ((A * A &&& 0x1fffffff#64) * T + A * ((T * T) >>> 29)) * 3#64 +
      0x1fffffff#64) >>> 29 =
      BitVec.ofNat 64 ((d2 + (al * t + X * th) * 3 + 536870911) / 536870912) :=
    cbrt64_carry (cbrt64_add_toNat (cbrt64_lit_toNat d2 (by omega))
      (cbrt64_mul_toNat (cbrt64_add_toNat (cbrt64_mul_toNat eal hT (by omega))
        (cbrt64_mul_toNat hA eth (by omega)) (by omega)) (cbrt64_lit_toNat 3 (by decide)) (by omega))
      (by omega)) (by omega)
  rw [e3]
  generalize hd3 : (d2 + (al * t + X * th) * 3 + 536870911) / 536870912 = d3 at *
  have hd3' : d3 < 4294967296 := by omega
  -- `c3 - d3` and its sign
  have hP' : t * ah < 4503599627370496 := by
    have := Nat.mul_le_mul ht1 (show ah ≤ 2097152 by omega); omega
  have eo : ((T * ((A * A) >>> 29) * 0xfffffffffffffffd#64 + R) - BitVec.ofNat 64 d3).sshiftRight 63 =
      BitVec.ofNat 64 (if (Rn : Int) - 3 * (t * ah) < d3 then 2 ^ 64 - 1 else 0) := by
    apply BitVec.eq_of_toNat_eq
    have ec : (T * ((A * A) >>> 29) * 0xfffffffffffffffd#64 + R).toNat =
        ((t * ah * 18446744073709551613) % 2 ^ 64 + Rn) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul, cbrt64_mul_toNat hT eah (by omega), hR,
        BitVec.toNat_ofNat]
    rw [cbrt64_sshiftRight63, BitVec.toNat_sub, ec, cbrt64_lit_toNat d3 (by omega),
      cbrt64_lit_toNat _ (by split <;> simp)]
    have := cbrt64_over Rn (t * ah) d3 hRn52 hP' hd3'
    rw [Nat.mod_eq_of_lt (show d3 < 2 ^ 64 by omega)] at this
    exact this
  rw [eo]
  -- `(G + 1) / 2`
  have eb : (T + (A <<< 29) + 1#64) >>> 1 = BitVec.ofNat 64 ((t + X * 536870912 + 1) / 2) := by
    apply BitVec.eq_of_toNat_eq
    have hs : (A <<< 29).toNat = X * 536870912 := by
      rw [BitVec.toNat_shiftLeft, hA, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_ushiftRight, cbrt64_add_toNat (cbrt64_add_toNat hT hs (by omega))
      (cbrt64_lit_toNat 1 (by decide)) (by omega), Nat.shiftRight_eq_div_pow,
      cbrt64_lit_toNat _ (by omega)]
  rw [eb]
  -- the small facts, before the cubes enter the context
  have hGo : (X * 536870912 + t) % 2 = 1 := by omega
  have hG : 2 * ((X * 536870912 + B) / 2) + 1 = X * 536870912 + t := by omega
  have hH : (t + X * 536870912 + 1) / 2 = (X * 536870912 + t + 1) / 2 := by rw [Nat.add_comm t]
  have hH1 : 1 ≤ (X * 536870912 + t + 1) / 2 := by omega
  have hXK : 2 ≤ X * 536870912 + B := by omega
  have hH2 : (X * 536870912 + t + 1) / 2 < 2 ^ 63 := by simp only [Nat.reducePow]; omega
  have hH3 : (X * 536870912 + t + 1) / 2 < 18446744073709551616 := by omega
  have hd3e : ((((al * t + X * th) * 3) + ((th * t + X * tl * 3) +
      (t * tl + 536870911) / 536870912 + 536870911) / 536870912 + 536870911) / 536870912) = d3 := by
    rw [Nat.mul_comm t tl, Nat.mul_comm X tl, hd1, Nat.add_right_comm (th * t) (tl * X * 3) d1, hd2,
      Nat.add_comm ((al * t + X * th) * 3) d2, hd3]
  rw [BitVec.toNat_add, BitVec.toNat_add, hH, cbrt64_lit_toNat _ hH3,
    cbrt64_lit_toNat _ (by split <;> decide), cbrt64_finish _ _ _ top.isLt hH1 hH2]
  -- the sign of `W - G³`, and the pick
  have hsg := cbrt64_sign X Rn t ah al th tl hXX' htt' hto
  rw [hd3e, Int.mul_assoc] at hsg
  have hz := cbrt64_z hq
  obtain ⟨Xb1, Xb2⟩ := cbrt_icbrt_spec ((X * X * X + Rn) * (536870912 * 536870912 * 536870912))
  have hW2 := cbrt64_even_W (X * X * X + Rn)
  have hXb : 1 ≤ icbrt ((X * X * X + Rn) * (536870912 * 536870912 * 536870912)) :=
    Nat.le_of_succ_le_succ (Nat.le_trans hXK hz.2)
  have hpick := cbrt64_pick Xb1 Xb2 hW2 hXb hz.1 hz.2
  simp only [hG] at hpick
  obtain ⟨p1, p2, p3⟩ := hpick
  refine ⟨_, p1, p2, p3, ?_⟩
  have hodd := cbrt64_odd_cube hGo
  congr 2
  by_cases hc : (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t) <
      (X * X * X + Rn) * (536870912 * 536870912 * 536870912)
  · have hn : ¬ ((Rn : Int) - 3 * ((t : Int) * ah) < d3) := fun h =>
      Nat.lt_asymm hc (hsg.2 h)
    rw [ite_eq_right_iff.2 (fun h => absurd h hn), ite_eq_left_iff.2 (fun h => absurd hc h)]
  · have hne : (X * X * X + Rn) * (536870912 * 536870912 * 536870912) ≠
        (X * 536870912 + t) * (X * 536870912 + t) * (X * 536870912 + t) := fun h => by
      rw [h, hodd] at hW2; exact absurd hW2 (by decide)
    have hlt := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hc) hne
    rw [ite_eq_left_iff.2 (fun h => absurd (hsg.1 hlt) h), ite_eq_right_iff.2 (fun h => absurd h hc)]

/-- The rounded root of `W` in `[2^159, 2^162)` is in `[2^52, 2^53]`. -/
theorem cbrt64_F_range {W F : Nat} (h1 : (2 * F - 1) * (2 * F - 1) * (2 * F - 1) < W)
    (h2 : W < (2 * F - 1 + 2) * (2 * F - 1 + 2) * (2 * F - 1 + 2))
    (hW1 : 2 ^ 53 * 2 ^ 53 * 2 ^ 53 ≤ W) (hW2 : W < 2 ^ 54 * 2 ^ 54 * 2 ^ 54) :
    2 ^ 52 ≤ F ∧ F ≤ 2 ^ 53 := by
  constructor
  · apply Nat.le_of_not_lt; intro hlt
    have : (2 * F - 1 + 2) * (2 * F - 1 + 2) * (2 * F - 1 + 2) ≤ 2 ^ 53 * 2 ^ 53 * 2 ^ 53 :=
      cbrt_cube_le (by omega)
    omega
  · apply Nat.le_of_not_lt; intro hlt
    have : 2 ^ 54 * 2 ^ 54 * 2 ^ 54 ≤ (2 * F - 1) * (2 * F - 1) * (2 * F - 1) :=
      cbrt_cube_le (by omega)
    omega

/-- The tail from the join: for `2^52 ≤ w < 2^55`, `cbrtTail w q x` is the sign and exponent
field `top = (q << 52) | (x & 2^63)` plus `F`, the integer nearest `∛(w·2^104)`:
`(2F - 1)³ < w·2^107 < (2F + 1)³`, `2^52 ≤ F ≤ 2^53`. -/
theorem cbrtTail_spec (w q x : BitVec 64) (h1 : 4503599627370496 ≤ w.toNat)
    (h2 : w.toNat < 36028797018963968) :
    ∃ F : Nat, (2 * F - 1) * (2 * F - 1) * (2 * F - 1) < w.toNat * 2 ^ 107 ∧
      w.toNat * 2 ^ 107 < (2 * F - 1 + 2) * (2 * F - 1 + 2) * (2 * F - 1 + 2) ∧
      2 ^ 52 ≤ F ∧ F ≤ 2 ^ 53 ∧
      (cbrtTail w q x).toNat = ((q <<< 52 ||| x &&& 0x8000000000000000#64).toNat + F) % 2 ^ 64 := by
  have hW1 : 2 ^ 53 * 2 ^ 53 * 2 ^ 53 ≤ w.toNat * 2 ^ 107 := by
    simp only [Nat.reducePow, Nat.reduceMul]; omega
  have hW2 : w.toNat * 2 ^ 107 < 2 ^ 54 * 2 ^ 54 * 2 ^ 54 := by
    simp only [Nat.reducePow, Nat.reduceMul]; omega
  obtain ⟨hA, hX1, hX2, hR⟩ := cbrt64_A w h1 h2
  obtain ⟨c1, c2⟩ := cbrt_icbrt_spec (w.toNat * 1048576)
  generalize hXd : icbrt (w.toNat * 1048576) = X at hA hX1 hX2 hR c1 c2
  have hRn : w.toNat * 1048576 - X * X * X ≤ 3 * (X * X) + 3 * X := by
    have := cbrt64_rem_bound c2; omega
  have hW : (X * X * X + (w.toNat * 1048576 - X * X * X)) * (536870912 * 536870912 * 536870912) =
      w.toNat * 2 ^ 107 := by
    rw [Nat.add_sub_cancel' c1, Nat.mul_assoc]
  unfold cbrtTail cbrtTail1
  dsimp only
  generalize cbrtA1 (w <<< 20) (cbrtZ w) = A at hA hR ⊢
  generalize (w <<< 20) - A * A * A = R at hR ⊢
  generalize q <<< 52 ||| x &&& 0x8000000000000000#64 = top
  have hP := cbrt64_P A R hA hR hX1 hX2 hRn
  generalize hPd : (R / A + A * A * 3#64 + 0xfffffffffffffffc#64) >>> 17 = P at hP ⊢
  obtain ⟨F, f1, f2, f3, f4⟩ := cbrt64_tail2 top R P A hA hR hX1 hX2 hRn hP.1
  rw [hW] at f1 f2
  exact ⟨F, f1, f2, (cbrt64_F_range f1 f2 hW1 hW2).1, (cbrt64_F_range f1 f2 hW1 hW2).2, f4⟩

/-- The divisors of the last two stages, `A` and `P`, are not zero. -/
theorem cbrt64_AP_ne (w : BitVec 64) (h1 : 4503599627370496 ≤ w.toNat)
    (h2 : w.toNat < 36028797018963968) :
    ¬ cbrtA1 (w <<< 20) (cbrtZ w) = 0#64 ∧ ¬ cbrtP1 (w <<< 20) (cbrtZ w) = 0#64 := by
  obtain ⟨hA, hX1, hX2, hR⟩ := cbrt64_A w h1 h2
  obtain ⟨c1, c2⟩ := cbrt_icbrt_spec (w.toNat * 1048576)
  generalize icbrt (w.toNat * 1048576) = X at hA hX1 hX2 hR c1 c2
  have hRn : w.toNat * 1048576 - X * X * X ≤ 3 * (X * X) + 3 * X := by
    have := cbrt64_rem_bound c2; omega
  have hP := cbrt64_P _ _ hA hR hX1 hX2 hRn
  constructor
  · intro h; rw [h] at hA; simp at hA; omega
  · intro h
    unfold cbrtP1 at h
    dsimp only at h
    rw [h] at hP; simp at hP; omega

end Builtins.Float