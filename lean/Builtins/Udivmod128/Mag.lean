import Builtins.Udivmod128

/-!
# Sharper CU facts for the u128 division paths

Lemmas the CU potentials of `__udivti3`/`__umodti3` use to charge less on the inputs that
cannot meet a costly branch:

* `kle1`: on the 64-bit quotient path, the first digit's estimate `ut / vn1` exceeds the
  digit by at most 1 (not 2) when `ut ≤ 2^62`, so the first `divlu_norm` loop takes at most
  one correction. `ut = n_hi >> 1`, so this holds for every dividend with `n_hi ≤ 2^63`,
  the magnitudes of `i128` values among them (`__divti3`, `__modti3`).
* `q33_close`/`q33_close_max`: on the 33-bit quotient path, a quotient of at most 3 (the
  `Close` operands, `close_div_le`) is at most one above the estimate, so the correction
  loop runs at most once.
* `lcost_entry_m`: `lcost_entry`'s form for an estimate at most 1 above the digit.
-/

namespace Builtins.Udivmod128

/-- The first digit's estimate with `ut ≤ 2^62` (a halved dividend's high word with
`n_hi ≤ 2^63`) is at most one above the digit: `(q - 1)·v ≤ ut·2^32`, because
`(q - 1)·vn0 < 2^31·2^32 ≤ vn1·2^32` for `q = ut / vn1 ≤ 2^31`. -/
theorem kle1 {ut un v vn1 vn0 : Nat} (hv : v = vn1 * 2 ^ 32 + vn0) (hvn1 : 2 ^ 31 ≤ vn1)
    (hvn0 : vn0 < 2 ^ 32) (hut : ut ≤ 2 ^ 62) :
    ut / vn1 ≤ (ut * 2 ^ 32 + un) / v + 1 := by
  have hv1 : 0 < vn1 := by omega
  generalize hq : ut / vn1 = q
  have hqv : q * vn1 ≤ ut := by rw [← hq]; exact Nat.div_mul_le_self _ _
  have hq31 : q ≤ 2 ^ 31 := by
    rw [← hq]
    refine Nat.le_trans (Nat.div_le_div_right hut) ?_
    refine Nat.le_trans (Nat.div_le_div_left hvn1 (by decide)) ?_
    decide
  by_cases h1 : q ≤ 1
  · generalize (ut * 2 ^ 32 + un) / v = t; omega
  · have hvp : 0 < v := by omega
    have hb : (q - 1) * vn0 ≤ 2 ^ 31 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
    have hs : (q - 1) * vn1 + vn1 = q * vn1 := by
      rw [← Nat.succ_mul]; congr 1; omega
    have h31 : 2 ^ 31 * 2 ^ 32 ≤ vn1 * 2 ^ 32 := Nat.mul_le_mul_right _ hvn1
    have hle : (q - 1) * v ≤ ut * 2 ^ 32 + un := by
      rw [hv, Nat.mul_add, ← Nat.mul_assoc]
      have : ((q - 1) * vn1 + vn1) * 2 ^ 32 ≤ ut * 2 ^ 32 := by
        rw [hs]; exact Nat.mul_le_mul_right _ hqv
      rw [Nat.add_mul] at this
      omega
    have := (Nat.le_div_iff_mul_le hvp).mpr hle
    omega

/-- Into a `divlu_norm` loop whose estimate is at most one above the digit: at most one
correction. The goal's shape is `lcost_entry`'s, with the potential's class terms `t + m`. -/
theorem lcost_entry_m {a b k q d r x t m K K' : Nat} (hq : q ≤ d + 1)
    (hx : x + a + b + k + K ≤ m + K') :
    x + (LCost a b k (q - d) r + t + K) ≤ t + m + K' := by
  unfold LCost
  have : q - d ≤ 1 := by omega
  have : min (min 1 (q - d)) (q - d - min 1 (q - d) + (1 - r / 2 ^ 31)) ≤ 1 := by omega
  have : k * min (min 1 (q - d)) (q - d - min 1 (q - d) + (1 - r / 2 ^ 31)) ≤ k := by
    have := Nat.mul_le_mul_left k this; simpa using this
  have : b * (q - d) ≤ b * 1 := Nat.mul_le_mul_left b (by omega)
  omega

/-- `lcost_entry` with the potential's class terms `t + m`. -/
theorem lcost_entry_t {a b k q d r x t m K K' : Nat} (hq : q ≤ d + 2)
    (hx : x + a + 2 * b + k + K ≤ m + K') :
    x + (LCost a b k (q - d) r + t + K) ≤ t + m + K' := by
  unfold LCost
  have : q - d ≤ 2 := by omega
  have : min (min 1 (q - d)) (q - d - min 1 (q - d) + (1 - r / 2 ^ 31)) ≤ 1 := by omega
  have : k * min (min 1 (q - d)) (q - d - min 1 (q - d) + (1 - r / 2 ^ 31)) ≤ k := by
    have := Nat.mul_le_mul_left k this; simpa using this
  have : b * (q - d) ≤ b * 2 := Nat.mul_le_mul_left b (by omega)
  omega

/-- The 33-bit estimate `q̂ = nt / (dt + 1)` with `q̂ < dt`: the quotient is at most
`q̂ + 1`, since `N < (nt + 1)·W ≤ (q̂ + 1)(dt + 1)·W ≤ (q̂ + 1)·D + (q̂ + 1)·W` and
`(q̂ + 1)·W ≤ dt·W ≤ D`. -/
theorem q33_est1 {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (hqd : nt / (dt + 1) < dt) :
    N < (nt / (dt + 1) + 2) * D := by
  generalize hq : nt / (dt + 1) = q at hqd
  have hq2 : nt < (q + 1) * (dt + 1) := by
    rw [← hq]; have := Nat.lt_mul_div_succ nt (Nat.succ_pos dt)
    rw [Nat.mul_comm] at this; exact this
  have hN2 : N < (nt + 1) * W := by
    rw [hnt]; have := Nat.lt_mul_div_succ N hW; rw [Nat.mul_comm] at this; exact this
  have hD1 : dt * W ≤ D := by rw [hdt]; exact Nat.div_mul_le_self _ _
  have e1 : (nt + 1) * W ≤ (q + 1) * (dt + 1) * W := Nat.mul_le_mul_right _ hq2
  have e2 : (q + 1) * (dt + 1) * W = (q + 1) * (dt * W) + (q + 1) * W := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]
  have e3 : (q + 1) * (dt * W) ≤ (q + 1) * D := Nat.mul_le_mul_left _ hD1
  have e4 : (q + 1) * W ≤ dt * W := Nat.mul_le_mul_right _ (by omega)
  have e5 : (q + 2) * D = (q + 1) * D + D := by rw [Nat.add_mul (q + 1) 1, Nat.one_mul]
  omega

/-- `q33_est1` in the form of the bytecode, for a quotient of at most 3 (`2^31 ≤ dt`). -/
theorem q33_close {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (h31 : 2 ^ 31 ≤ dt) (hdt64 : dt + 1 < 2 ^ 64) (hD : 0 < D)
    (hle : nt / ((dt + 1) % 2 ^ 64) * D ≤ N) (h3 : N / D ≤ 3) :
    N / D ≤ nt / ((dt + 1) % 2 ^ 64) + 1 := by
  rw [Nat.mod_eq_of_lt hdt64] at hle ⊢
  have hq : nt / (dt + 1) ≤ N / D := (Nat.le_div_iff_mul_le hD).mpr hle
  have := q33_est1 hW hnt hdt (by omega)
  have : N / D < nt / (dt + 1) + 2 := (Nat.div_lt_iff_lt_mul hD).mpr this
  omega

/-- With `dt = 2^64 - 1` (estimate 0) the quotient is at most 1: `N < 2^64·W ≤ 2·D`. -/
theorem q33_close_max {N D W nt dt : Nat} (hW : 0 < W) (hnt : nt = N / W) (hdt : dt = D / W)
    (hmax : dt = 2 ^ 64 - 1) (h64 : nt < 2 ^ 64) (hD : 0 < D) : N / D ≤ 1 := by
  have hN2 : N < (nt + 1) * W := by
    rw [hnt]; have := Nat.lt_mul_div_succ N hW; rw [Nat.mul_comm] at this; exact this
  have hD1 : dt * W ≤ D := by rw [hdt]; exact Nat.div_mul_le_self _ _
  have : (nt + 1) * W ≤ 2 ^ 64 * W := Nat.mul_le_mul_right _ (by omega)
  have : 2 ^ 64 * W ≤ 2 * (dt * W) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have : N / D < 2 := (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
  omega

/-- With `vn0 = 0` (a divisor whose low 32 bits are 0) the digit estimate is the digit. -/
theorem kle0 {ut un v vn1 : Nat} (hv : v = vn1 * 2 ^ 32 + 0) (hun : un < 2 ^ 32) :
    ut / vn1 ≤ (ut * 2 ^ 32 + un) / v := by
  rw [hv, Nat.add_zero, Nat.mul_comm vn1, ← Nat.div_div_eq_div_mul]
  have : (ut * 2 ^ 32 + un) / 2 ^ 32 = ut := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hun, Nat.zero_add]
  rw [this]; exact Nat.le_refl _

/-- Into a `divlu_norm` loop whose estimate is the digit: no correction. -/
theorem lcost_entry_0 {a b k q d r x t m K K' : Nat} (hq : q ≤ d)
    (hx : x + a + K ≤ m + K') :
    x + (LCost a b k (q - d) r + t + K) ≤ t + m + K' := by
  unfold LCost
  have : q - d = 0 := by omega
  rw [this]; simp; omega

/-- The 64-bit path's normalized divisor `v1 = d >> (64 - s)` (`s = clz(d_hi) > 32`) of a
divisor with `d_lo = 0` has its low 32 bits 0. -/
theorem v1_lo_zero {D h s : Nat} (hD : D = h * 2 ^ 64 + 0) (hs : 32 < s) (hs64 : s < 64) :
    D / 2 ^ (64 - s) % 2 ^ 32 = 0 := by
  have e : h * 2 ^ 64 = (h * 2 ^ (s - 32) * 2 ^ 32) * 2 ^ (64 - s) := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; omega
  rw [hD, Nat.add_zero, e, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact Nat.mul_mod_left _ _

/-- A divisor of a power of two is a power of two. -/
theorem dvd_two_pow {D : Nat} : ∀ k, D ∣ 2 ^ k → ∃ j, j ≤ k ∧ D = 2 ^ j
  | 0, h => ⟨0, Nat.le_refl _, by simpa using Nat.dvd_one.mp h⟩
  | k + 1, h => by
    rcases Nat.mod_two_eq_zero_or_one D with h2 | h2
    · obtain ⟨D', rfl⟩ : 2 ∣ D := Nat.dvd_of_mod_eq_zero h2
      have : D' ∣ 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k)] at h
        exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by decide) h
      obtain ⟨j, hj, rfl⟩ := dvd_two_pow k this
      exact ⟨j + 1, by omega, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    · have hc : Nat.Coprime D 2 := by
        unfold Nat.Coprime; rw [Nat.gcd_comm, Nat.gcd_rec, h2]; rfl
      have : D ∣ 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm] at h
        exact hc.dvd_of_dvd_mul_left h
      obtain ⟨j, hj, hD⟩ := dvd_two_pow k this
      exact ⟨j, by omega, hD⟩

/-- The final correction's costliest exit of `__umodti3` (`r_hi = d_hi`, `r_lo ≥ d_lo`: the
partial remainder `N - P` is `D` plus less than `2^64`) on `N = 2^127` with a remainder whose
low word is 0: then `D` divides `2^127`, so `d_lo = 0`. -/
theorem costly_dl {N D P Rl dh dl : Nat} (hD : D = dh * 2 ^ 64 + dl) (hdl : dl < 2 ^ 64)
    (hdh : 0 < dh) (hPD : P % D = 0) (hP : P ≤ N) (hN2 : N < P + 2 * D)
    (hR : N - P = dh * 2 ^ 64 + Rl) (hRl : dl ≤ Rl) (hRl64 : Rl < 2 ^ 64) (hN : N = 2 ^ 127)
    (hr : N % D % 2 ^ 64 = 0) : dl = 0 := by
  have hDpos : 0 < D := by omega
  obtain ⟨c, hc⟩ : D ∣ P := Nat.dvd_of_mod_eq_zero hPD
  have hNe : N = (c + 1) * D + (Rl - dl) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, ← hc]; omega
  have hlt : Rl - dl < D := by
    have : 2 ^ 64 ≤ dh * 2 ^ 64 := Nat.le_mul_of_pos_left _ hdh
    omega
  have hmod : N % D = Rl - dl := by
    rw [hNe, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have h0 : N % D = 0 := by rw [hmod] at hr ⊢; omega
  obtain ⟨j, hj, hDj⟩ := dvd_two_pow 127 (hN ▸ Nat.dvd_of_mod_eq_zero h0)
  have hj64 : 64 ≤ j := by
    refine Nat.le_of_not_lt fun h => ?_
    have : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    have : 2 ^ 64 ≤ dh * 2 ^ 64 := Nat.le_mul_of_pos_left _ hdh
    omega
  have : D % 2 ^ 64 = 0 := by
    rw [hDj, show j = (j - 64) + 64 by omega, Nat.pow_add]; exact Nat.mul_mod_left _ _
  rw [hD, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hdl] at this
  exact this

end Builtins.Udivmod128
