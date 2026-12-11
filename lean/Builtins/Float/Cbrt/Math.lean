import Builtins.Float.CbrtMath

/-!
# `cbrt`: the arithmetic of the last 29 bits and of the final test (proved)

Over `Nat`/`Int`, with no reference to bytecode. `K = 2^29`.

* Stage 3 (`cbrt64_stage3`): from `A = ⌊∛N⌋` in `[2^24, 2^25)` and its remainder
  `R = N - A³ ≤ 3A² + 3A`, the quotients `Q = R / A`, `P = (3A² + Q - 4) / 2^17` and
  `B = (R·2^12) / P` give `X ≤ A·K + B ≤ X + 1` for `X = ⌊∛(N·K³)⌋`: the cube root of `N` is
  `A + δ` with `R = 3A²δ + 3Aδ² + δ³`, `K·δ = K·R / (3A² + 3Aδ + δ²)`, and `B` is at most
  `0.1` above it (`3A² + Q - 4 ≤ 3A² + 3Aδ + δ²`, and the truncations cost less than `0.1`).
  `cbrt64_upper` is the lower bound on `B` (`(A·K + B + 1)³ > N·K³`), `cbrt64_lower` the
  upper one (`(A·K + B - 1)³ ≤ N·K³`), `cbrt64_B_le` the crude `B ≤ K + 128` both use.
* The final test (`cbrt64_sign`): `N·K³ - (A·K + t)³ = K³·c3 - K²·c2 - K·c1 - c0` with
  `A² = ah·K + al`, `t² = th·K + tl`, `c3 = R - 3t·ah`, `c2 = 3(t·al + A·th)`,
  `c1 = 3A·tl + t·th`, `c0 = t·tl`; and (`cbrt64_chain`) its sign is that of `c3 - d3`, the
  low terms carried up by ceiling divisions.
* The pick (`cbrt64_pick`): from `z` with `X ≤ z ≤ X + 1` (`X = ⌊∛W⌋`, `W` even), the odd
  `G = z | 1` and the sign of `W - G³` give the odd `G'` (`G` or `G - 2`) with
  `G'³ < W < (G' + 2)³`, which is what `cbrt_rne` takes.
-/

namespace Builtins.Float

/-! ## Stage 3 -/

/-- A `Nat` fact `h` (`≤`, `<`, `=`) as its `Int` cast, products and sums pushed in. -/
macro "cbrt64_cast " h:term : tactic => `(tactic| first
  | (have h' := Int.ofNat_le.2 $h; simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at h'; exact h')
  | (have h' := Int.ofNat_lt.2 $h; simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at h'; exact h')
  | (have h' := congrArg (fun n : Nat => (n : Int)) $h; simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int] at h'; exact h'))

/-- The quotients of stage 3. -/
structure Cbrt64Q (A R Q P B : Nat) : Prop where
  hA1 : 16777216 ≤ A
  hA2 : A < 33554432
  hR : R ≤ 3 * (A * A) + 3 * A
  hQ : Q = R / A
  hP : P = (3 * (A * A) + Q - 4) / 131072
  hB : B = R * 4096 / P

theorem cbrt64_AA {A : Nat} (h : 16777216 ≤ A) : 16777216 * A ≤ A * A :=
  Nat.mul_le_mul_right A h

theorem cbrt64_P_pos {A R Q P B : Nat} (h : Cbrt64Q A R Q P B) : 0 < P := by
  have := cbrt64_AA h.hA1
  have := h.hA1
  rw [h.hP]; apply Nat.div_pos _ (by decide); omega

/-- The quotients as inequalities. -/
theorem cbrt64_Q_facts {A R Q P B : Nat} (h : Cbrt64Q A R Q P B) :
    Q * A ≤ R ∧ R < (Q + 1) * A ∧ P * 131072 ≤ 3 * (A * A) + Q - 4 ∧
      3 * (A * A) + Q - 4 < (P + 1) * 131072 ∧ B * P ≤ R * 4096 ∧ R * 4096 < (B + 1) * P ∧
      4 ≤ 3 * (A * A) + Q := by
  have hAA := cbrt64_AA h.hA1
  have hA1 := h.hA1
  have hP0 := cbrt64_P_pos h
  have hA0 : 0 < A := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [h.hQ]; exact Nat.div_mul_le_self _ _
  · rw [h.hQ, Nat.add_mul, Nat.one_mul]
    have := Nat.lt_mul_div_succ R hA0; rw [Nat.mul_add, Nat.mul_one] at this
    rw [Nat.mul_comm]; omega
  · rw [h.hP]; omega
  · rw [h.hP]; omega
  · rw [h.hB]; exact Nat.div_mul_le_self _ _
  · rw [h.hB]
    have := Nat.lt_mul_div_succ (R * 4096) hP0
    rw [Nat.mul_comm (R * 4096 / P + 1)]; exact this

/-- `B ≤ 2^29 + 128`. -/
theorem cbrt64_B_le {A R Q P B : Nat} (h : Cbrt64Q A R Q P B) : B ≤ 536870912 + 128 := by
  have hAA := cbrt64_AA h.hA1
  obtain ⟨-, -, -, hPu, hBl, -, -⟩ := cbrt64_Q_facts h
  apply Nat.le_of_not_lt; intro hlt
  have h1 : (536870912 + 129) * P ≤ B * P := Nat.mul_le_mul_right P (by omega)
  have hR := h.hR
  have hA1 := h.hA1
  generalize A * A = A2 at *
  generalize B * P = BP at *
  omega

/-- The core of `cbrt64_upper`, over `Int`. -/
theorem cbrt64_upper_core (A s R D Q : Int) (h1 : R * 536870912 < s * D)
    (h2 : D + 4 = 3 * (A * A) + Q) (h3 : Q * A ≤ R) (h4 : s * R + 1 ≤ 4 * (A * A) * 536870912)
    (hA : 0 < A) (hs : 0 ≤ s) :
    (A * A * A + R) * (536870912 * 536870912 * 536870912) <
      (A * 536870912 + s) * (A * 536870912 + s) * (A * 536870912 + s) := by
  have hsA : 0 ≤ s * A := Int.mul_nonneg hs (Int.le_of_lt hA)
  -- `K·(R - 4A) < 3A²s`
  have j1 : A * (R * 536870912) < A * (s * D) := Int.mul_lt_mul_of_pos_left h1 hA
  have j2 : A * D + 4 * A ≤ 3 * (A * A * A) + R := by
    have : A * (D + 4) = A * (3 * (A * A) + Q) := by rw [h2]
    have : Q * A ≤ R := h3
    grind
  have j3 : s * (A * D + 4 * A) ≤ s * (3 * (A * A * A) + R) := Int.mul_le_mul_of_nonneg_left j2 hs
  have c1 : A * (536870912 * (R - 4 * A)) < A * (3 * (A * A) * s) := by
    clear h1 h2 h3 j2; grind
  have c1' : 536870912 * (R - 4 * A) < 3 * (A * A) * s := Int.lt_of_mul_lt_mul_left c1 (Int.le_of_lt hA)
  -- `K·(Q - 4) < 3As`
  have c2 : A * (536870912 * (Q - 4)) < A * (3 * A * s) := by
    have : 536870912 * (Q * A) ≤ 536870912 * R := Int.mul_le_mul_of_nonneg_left h3 (by decide)
    clear h1 h2 j1 j2 j3 c1 h4; grind
  have c2' : 536870912 * (Q - 4) < 3 * A * s := Int.lt_of_mul_lt_mul_left c2 (Int.le_of_lt hA)
  -- the cube
  have m1 : R * 536870912 * (536870912 * 536870912) < s * D * (536870912 * 536870912) :=
    Int.mul_lt_mul_of_pos_right h1 (by decide)
  have m2 : s * 536870912 * (536870912 * (Q - 4)) ≤ s * 536870912 * (3 * A * s) :=
    Int.mul_le_mul_of_nonneg_left (Int.le_of_lt c2') (Int.mul_nonneg hs (by decide))
  have m3 : 0 ≤ s * s * s := Int.mul_nonneg (Int.mul_nonneg hs hs) hs
  have hD : D = 3 * (A * A) + Q - 4 := by omega
  subst hD
  clear h1 h2 h3 h4 j1 j2 j3 c1 c1' c2 c2' hsA
  grind

set_option maxRecDepth 100000 in
/-- Stage 3, from above: `(A·K + B + 1)³ > (A³ + R)·K³`. -/
theorem cbrt64_upper {A R Q P B : Nat} (h : Cbrt64Q A R Q P B) :
    (A * A * A + R) * (536870912 * 536870912 * 536870912) <
      (A * 536870912 + (B + 1)) * (A * 536870912 + (B + 1)) * (A * 536870912 + (B + 1)) := by
  obtain ⟨hQl, -, hPl, -, -, hBu, h4⟩ := cbrt64_Q_facts h
  have hB := cbrt64_B_le h
  have hA1 := h.hA1
  have hR := h.hR
  have hAA := cbrt64_AA hA1
  generalize hs : B + 1 = s at *
  have g1 : R * 536870912 < s * (3 * (A * A) + Q - 4) := by
    have := Nat.mul_le_mul_left s hPl
    rw [← Nat.mul_assoc] at this
    omega
  generalize hDd : 3 * (A * A) + Q - 4 = D at g1
  have hD4 : D + 4 = 3 * (A * A) + Q := by omega
  have hsR : s * R + 1 ≤ 4 * (A * A) * 536870912 := by
    have := Nat.mul_le_mul (show s ≤ 536870912 + 129 by omega) hR
    generalize A * A = A2 at *
    generalize s * R = SR at *
    omega
  have := cbrt64_upper_core A s R D Q (by cbrt64_cast g1) (by cbrt64_cast hD4)
    (by cbrt64_cast hQl) (by cbrt64_cast hsR) (by omega) (by omega)
  apply Int.ofNat_lt.1
  simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]
  exact this

/-- The core of `cbrt64_lower`, over `Int` (`B = s + 1`). -/
theorem cbrt64_lower_core (A s R D Q : Int) (f1 : (s + 1) * D ≤ R * 536870912 + 131071 * (s + 1))
    (f2 : D + 4 = 3 * (A * A) + Q) (f3 : R + 1 ≤ Q * A + A) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hA1 : 16777216 ≤ A) (hs : 0 ≤ s) (hs2 : s + 1 ≤ 536870912 + 128) :
    (A * 536870912 + s) * (A * 536870912 + s) * (A * 536870912 + s) ≤
      (A * A * A + R) * (536870912 * 536870912 * 536870912) := by
  have hA : 0 < A := by omega
  -- `A·D ≥ 3A³ + R - 5A + 1`
  have a1 : 3 * (A * A * A) + R - 5 * A + 1 ≤ A * D := by
    have : A * (D + 4) = A * (3 * (A * A) + Q) := by rw [f2]
    clear f1 hs hs2; grind
  -- `3A³B ≤ ARK - BR + 131076AB - B`
  have b1 : A * ((s + 1) * D) ≤ A * (R * 536870912 + 131071 * (s + 1)) :=
    Int.mul_le_mul_of_nonneg_left f1 (Int.le_of_lt hA)
  have b2 : (s + 1) * (3 * (A * A * A) + R - 5 * A + 1) ≤ (s + 1) * (A * D) :=
    Int.mul_le_mul_of_nonneg_left a1 (by omega)
  -- `3A²B ≤ RK + 131075B`
  have c1 : 3 * (A * A) * (s + 1) ≤ R * 536870912 + 131075 * (s + 1) := by
    have : (s + 1) * (3 * (A * A) - 4) ≤ (s + 1) * D :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    clear a1 b1 b2 f3; grind
  have c2 : (s * 536870912) * (3 * (A * A) * s) ≤ (s * 536870912) * (3 * (A * A) * (s + 1)) :=
    Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left (by omega)
      (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega)))) (by omega)
  have c3 : (s * 536870912) * (3 * (A * A) * (s + 1)) ≤
      (s * 536870912) * (R * 536870912 + 131075 * (s + 1)) :=
    Int.mul_le_mul_of_nonneg_left c1 (by omega)
  -- the slack
  have hM : s * (s + 1) ≤ (536870912 + 128) * (536870912 + 128) :=
    Int.mul_le_mul (by omega) hs2 (by omega) (by decide)
  have hAB : A * (s + 1) ≤ A * (536870912 + 128) := Int.mul_le_mul_of_nonneg_left hs2 (by omega)
  have hs3 : s * s * s ≤ (536870912 + 128) * (536870912 + 128) * (536870912 + 128) :=
    Int.mul_le_mul (Int.mul_le_mul (by omega) (by omega) (by omega) (by decide)) (by omega)
      (by omega) (by decide)
  have hAs3 : A * (s * s * s) ≤ A * ((536870912 + 128) * (536870912 + 128) * (536870912 + 128)) :=
    Int.mul_le_mul_of_nonneg_left hs3 (by omega)
  have hA3 : 16777216 * 16777216 * A ≤ A * A * A := by
    have h1 : 16777216 * A ≤ A * A := Int.mul_le_mul_of_nonneg_right hA1 (by omega)
    have h2 : 16777216 * (16777216 * A) ≤ 16777216 * (A * A) := Int.mul_le_mul_of_nonneg_left h1 (by decide)
    have h3 : 16777216 * (A * A) ≤ A * (A * A) := Int.mul_le_mul_of_nonneg_right hA1 (by omega)
    grind
  have hsR : 0 ≤ R * s := Int.mul_nonneg hR hs
  have hA2s : 0 ≤ A * A * s := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hs
  have hsK : (s * 536870912) * (131075 * (s + 1)) ≤ 536870912 * 131075 * ((536870912 + 128) * (536870912 + 128)) := by
    have : (s * 536870912) * (131075 * (s + 1)) = 536870912 * 131075 * (s * (s + 1)) := by grind
    rw [this]; exact Int.mul_le_mul_of_nonneg_left hM (by decide)
  -- multiply the goal by `A`
  apply Int.le_of_mul_le_mul_left (a := A) _ hA
  clear f1 f2 f3 a1 c1 c2 hM hs3 hQ
  grind

set_option maxRecDepth 100000 in
/-- Stage 3, from below: `(A·K + B - 1)³ ≤ (A³ + R)·K³` (for `B ≥ 1`). -/
theorem cbrt64_lower {A R Q P B : Nat} (h : Cbrt64Q A R Q P B) (hB1 : 1 ≤ B) :
    (A * 536870912 + (B - 1)) * (A * 536870912 + (B - 1)) * (A * 536870912 + (B - 1)) ≤
      (A * A * A + R) * (536870912 * 536870912 * 536870912) := by
  obtain ⟨-, hQu, -, hPu, hBl, -, h4⟩ := cbrt64_Q_facts h
  have hB := cbrt64_B_le h
  have hA1 := h.hA1
  have f1 : B * (3 * (A * A) + Q - 4) ≤ R * 536870912 + 131071 * B := by
    have h1 := Nat.mul_le_mul_left B (show 3 * (A * A) + Q - 4 ≤ P * 131072 + 131071 by
      rw [Nat.add_mul, Nat.one_mul] at hPu; omega)
    have e : B * (P * 131072 + 131071) = B * P * 131072 + 131071 * B := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B 131071]
    have h2 : B * P * 131072 ≤ R * 536870912 := by
      have := Nat.mul_le_mul_right 131072 hBl
      rw [Nat.mul_assoc R] at this; exact this
    calc B * (3 * (A * A) + Q - 4) ≤ B * (P * 131072 + 131071) := h1
      _ = B * P * 131072 + 131071 * B := e
      _ ≤ R * 536870912 + 131071 * B := Nat.add_le_add_right h2 _
  generalize hDd : 3 * (A * A) + Q - 4 = D at f1
  have hD4 : D + 4 = 3 * (A * A) + Q := by omega
  have hQu' : R + 1 ≤ Q * A + A := by rw [Nat.add_mul, Nat.one_mul] at hQu; omega
  obtain ⟨s, rfl⟩ : ∃ s, B = s + 1 := ⟨B - 1, by omega⟩
  rw [show s + 1 - 1 = s by omega]
  have := cbrt64_lower_core A s R D Q (by cbrt64_cast f1) (by cbrt64_cast hD4)
    (by cbrt64_cast hQu') (by omega) (by omega) (by cbrt64_cast hA1) (by omega) (by cbrt64_cast hB)
  apply Int.ofNat_le.1
  simp only [Int.natCast_mul, Int.natCast_add, Int.cast_ofNat_Int]
  exact this

/-! ## The final test -/

/-- `W - G³` in pieces: `N·K³ - (A·K + t)³ = K³·c3 - K²·c2 - K·c1 - c0`. -/
theorem cbrt64_sign_identity (A t R ah al th tl : Int)
    (ha : A * A = ah * 536870912 + al) (ht : t * t = th * 536870912 + tl) :
    (A * A * A + R) * (536870912 * 536870912 * 536870912) -
        (A * 536870912 + t) * (A * 536870912 + t) * (A * 536870912 + t) =
      536870912 * (536870912 * (536870912 * (R - 3 * t * ah) - 3 * (t * al + A * th)) -
        (3 * A * tl + t * th)) - t * tl := by
  grind

/-- One ceiling step: `K·Y - c ≥ 0` iff `Y ≥ ⌈c/K⌉`. -/
theorem cbrt64_ceil (Y : Int) (c : Nat) :
    0 ≤ 536870912 * Y - c ↔ (((c + 536870911) / 536870912 : Nat) : Int) ≤ Y := by
  omega

/-- The sign of `K·(K·(K·c3 - c2) - c1) - c0` is that of `c3 - d3`, the low terms carried up
by ceiling divisions. -/
theorem cbrt64_chain (c3 : Int) (c2 c1 c0 : Nat) :
    0 ≤ 536870912 * (536870912 * (536870912 * c3 - c2) - c1) - c0 ↔
      (((c2 + (c1 + (c0 + 536870911) / 536870912 + 536870911) / 536870912 + 536870911) /
        536870912 : Nat) : Int) ≤ c3 := by
  rw [cbrt64_ceil]
  generalize hd1 : (c0 + 536870911) / 536870912 = d1
  have e1 : ((d1 : Nat) : Int) ≤ 536870912 * (536870912 * c3 - c2) - c1 ↔
      0 ≤ 536870912 * (536870912 * c3 - c2) - ((c1 + d1 : Nat) : Int) := by
    rw [Int.natCast_add]; omega
  rw [e1, cbrt64_ceil]
  generalize hd2 : (c1 + d1 + 536870911) / 536870912 = d2
  have e2 : ((d2 : Nat) : Int) ≤ 536870912 * c3 - c2 ↔
      0 ≤ 536870912 * c3 - ((c2 + d2 : Nat) : Int) := by
    rw [Int.natCast_add]; omega
  rw [e2, cbrt64_ceil]

/-- The pick: `z` within `[X, X + 1]` of `X = ⌊∛W⌋` (`W` even, `X ≥ 1`); the odd `G = z | 1`
(as `2⌊z/2⌋ + 1`); then `F = (G + 1) / 2`, less one if `W < G³`, has the odd `2F - 1` with
`(2F - 1)³ < W < (2F + 1)³`. -/
theorem cbrt64_pick {W X z : Nat} (h1 : X * X * X ≤ W) (h2 : W < (X + 1) * (X + 1) * (X + 1))
    (hW : W % 2 = 0) (hX : 1 ≤ X) (hz1 : X ≤ z) (hz2 : z ≤ X + 1) :
    let G := 2 * (z / 2) + 1
    let F := if G * G * G < W then (G + 1) / 2 else (G + 1) / 2 - 1
    (2 * F - 1) * (2 * F - 1) * (2 * F - 1) < W ∧
      W < (2 * F - 1 + 2) * (2 * F - 1 + 2) * (2 * F - 1 + 2) ∧ 1 ≤ F := by
  intro G F
  have hodd : ∀ n : Nat, n % 2 = 1 → n * n * n % 2 = 1 := by
    intro n hn; rw [Nat.mul_mod, Nat.mul_mod n n, hn]
  have hG : G % 2 = 1 := by omega
  have hGlo : X ≤ G := by omega
  have hGhi : G ≤ X + 2 := by omega
  by_cases hc : G * G * G < W
  · have hF : F = (G + 1) / 2 := by simp only [F, hc, ↓reduceIte]
    rw [hF, show 2 * ((G + 1) / 2) - 1 = G by omega]
    refine ⟨hc, Nat.lt_of_lt_of_le h2 (cbrt_cube_le (by omega)), by omega⟩
  · have hF : F = (G + 1) / 2 - 1 := by simp only [F, hc, ↓reduceIte]
    have hG3 : 3 ≤ G := by
      apply Nat.le_of_not_lt; intro hlt
      have : G = 1 := by omega
      rw [this] at hc
      have := cbrt_cube_le hX
      omega
    rw [hF, show 2 * ((G + 1) / 2 - 1) - 1 = G - 2 by omega, show G - 2 + 2 = G by omega]
    have hne : G * G * G ≠ W := by
      intro h; have := hodd G hG; omega
    refine ⟨?_, by omega, by omega⟩
    have : (G - 2) * (G - 2) * (G - 2) ≤ X * X * X := cbrt_cube_le (by omega)
    have hne' : (G - 2) * (G - 2) * (G - 2) ≠ W := by
      intro h; have := hodd (G - 2) (by omega); omega
    omega

end Builtins.Float
