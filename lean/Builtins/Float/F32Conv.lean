import Ieee754.Binary32.IntConv
import Builtins.Float.Round
import Builtins.Float.Truncdfsf2Math

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_bounds log2_eq_of_bounds log2_mul_pow
  shiftRightRNE_mul_pow shiftRightRNE_mul_pow_self shiftRightRNE_le shiftRightRNE_ge)

/-- The end of `u32_bits` (`src/float/f32conv.rs`): round off the 8 low bits of `x`
(normalized to `[2^31, 2^32)`) and add the exponent field `e`. -/
def n32Tail (x e : BitVec 64) : BitVec 64 := ((x + ((x >>> 8) &&& 1#64) + 127#64) >>> 8) + e

/-- The last step (shift by 1); `z`: with the zero test on its shift side (a build that
knows `x ≠ 0` leaves it out). -/
def n32S1 (z : Bool) (x e : BitVec 64) : BitVec 64 :=
  if 0x7fffffff#64 < x then n32Tail x e
  else if z = true ∧ x = 0#64 then 0#64 else n32Tail (x <<< 1) (e + 0xffffffffff800000#64)

def n32S2 (z : Bool) (x e : BitVec 64) : BitVec 64 :=
  if 0x3fffffff#64 < x then n32S1 z x e else n32S1 z (x <<< 2) (e + 0xffffffffff000000#64)

def n32S4 (z : Bool) (x e : BitVec 64) : BitVec 64 :=
  if 0xfffffff#64 < x then n32S2 z x e else n32S2 z (x <<< 4) (e + 0xfffffffffe000000#64)

def n32S8 (z : Bool) (x e : BitVec 64) : BitVec 64 :=
  if 0xffffff#64 < x then n32S4 z x e else n32S4 z (x <<< 8) (e + 0xfffffffffc000000#64)

/-- `u32_bits x e`, step by step: the binary search normalizing `x < 2^32` to bit 31, then
`n32Tail`. -/
def n32Bits (z : Bool) (x e : BitVec 64) : BitVec 64 :=
  if 0xffff#64 < x then n32S8 z x e else n32S8 z (x <<< 16) (e + 0xfffffffff8000000#64)


/-! ## The model: an integer rounded to binary32 -/

/-- `Binary32.roundExact` of a nonzero integer `m` with `L = log2 m ≤ 63`, normalized to
`[2^P, 2^(P+1))` (`L ≤ P`, `24 ≤ P`): the exponent field `L + 126` (one below the
biased exponent: the rounded significand's implicit bit adds the one, and a carry to
`2^24` adds two) plus the significand `m · 2^(P - L)` rounded off at bit `P - 23`. -/
theorem roundExact32_int (s : Bool) (m P : Nat) (hm : m ≠ 0) (hL : Nat.log2 m ≤ P)
    (hP : 24 ≤ P) (h63 : Nat.log2 m ≤ 63) :
    Binary32.roundExact s m 0 = BitVec.ofNat 32 (Binary32.signBit s +
      ((Nat.log2 m + 126) * 2 ^ 23 + shiftRightRNE (m * 2 ^ (P - Nat.log2 m)) (P - 23))) := by
  obtain ⟨h1, h2⟩ := log2_bounds hm
  generalize hLd : Nat.log2 m = L at *
  -- the rounded significand, in `[2^23, 2^24]`
  have hmant : shiftRightRNE (m * 2 ^ (P - L)) (P - 23) =
      if L ≤ 23 then m * 2 ^ (23 - L) else shiftRightRNE m (L - 23) := by
    split
    · rw [show P - L = (23 - L) + (P - 23) by omega, Nat.pow_add, ← Nat.mul_assoc,
        shiftRightRNE_mul_pow_self]
    · rw [show P - 23 = (L - 23) + (P - L) by omega, shiftRightRNE_mul_pow m (by omega)]
  have hlo : 2 ^ 23 ≤ shiftRightRNE (m * 2 ^ (P - L)) (P - 23) := by
    refine Nat.le_trans ?_ (shiftRightRNE_ge _ _)
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add,
      show 23 + (P - 23) = L + (P - L) by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ h1
  have hhi : shiftRightRNE (m * 2 ^ (P - L)) (P - 23) ≤ 2 ^ 24 := by
    refine Nat.le_trans (shiftRightRNE_le _ _) ?_
    have : m * 2 ^ (P - L) / 2 ^ (P - 23) < 2 ^ 24 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
        show 24 + (P - 23) = (L + 1) + (P - L) by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
    omega
  rw [hmant] at hlo hhi ⊢
  unfold Binary32.roundExact
  rw [ite_eq_right hm, hLd]
  have hq : Binary32.quantum ((L : Int) + 0) = (L : Int) - 23 := by
    unfold Binary32.quantum; omega
  simp only [hq]
  by_cases h23 : L ≤ 23
  · rw [ite_eq_left (show (L : Int) - 23 ≤ 0 by omega),
      show ((0 : Int) - ((L : Int) - 23)).toNat = 23 - L by omega]
    rw [ite_eq_left h23] at hlo hhi ⊢
    have hne : m * 2 ^ (23 - L) ≠ 2 ^ 24 := by
      intro h
      have : m * 2 ^ (23 - L) < 2 ^ 24 := by
        rw [show (2 : Nat) ^ 24 = 2 ^ (L + 1) * 2 ^ (23 - L) by rw [← Nat.pow_add]; congr 1; omega]
        exact Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos _)
      omega
    rw [ite_eq_right hne]
    unfold Binary32.pack
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    apply congrArg (BitVec.ofNat 32)
    rw [show ((L : Int) - 23 + 150).toNat = L + 127 by omega]
    omega
  · rw [ite_eq_right (show ¬ ((L : Int) - 23 ≤ 0) by omega),
      show ((L : Int) - 23 - 0).toNat = L - 23 by omega]
    rw [ite_eq_right h23] at hlo hhi ⊢
    unfold Binary32.pack
    by_cases hc : shiftRightRNE m (L - 23) = 2 ^ 24
    · rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega), hc]
      apply congrArg (BitVec.ofNat 32)
      rw [show ((L : Int) - 23 + 1 + 150).toNat = L + 128 by omega]
      omega
    · rw [ite_eq_right hc, ite_eq_right (by omega), ite_eq_right (by omega)]
      apply congrArg (BitVec.ofNat 32)
      rw [show ((L : Int) - 23 + 150).toNat = L + 127 by omega]
      omega

/-! ## The normalization, generically

`P` is the bit the binary search normalizes to (31 for `u32_bits`, 62 for the upper
search of `u64_bits`); the tail rounds off the `P - 23` bits below the significand by
adding `2^(P - 24) - 1` and the kept lsb, then adds the exponent field `e`. -/

/-- The tail at bit `P`. -/
def tailP (P : Nat) (x e : BitVec 64) : BitVec 64 :=
  ((x + ((x >>> (P - 23)) &&& 1#64) + BitVec.ofNat 64 (2 ^ (P - 24) - 1)) >>> (P - 23)) + e

/-- What every stage computes: `x` shifted to bit `P`, `e` lowered by `2^23` per place. -/
def finP (P : Nat) (x e : BitVec 64) : BitVec 64 :=
  tailP P (x <<< (P - Nat.log2 x.toNat)) (e - BitVec.ofNat 64 ((P - Nat.log2 x.toNat) * 2 ^ 23))

/-- Shifting first by `k` (and lowering `e` by `k` places) ends in the same place. -/
theorem finP_shift (P : Nat) (x e : BitVec 64) (k : Nat) (hx : x.toNat ≠ 0)
    (hk : Nat.log2 x.toNat + k ≤ P) (hP : P < 64) :
    finP P (x <<< k) (e - BitVec.ofNat 64 (k * 2 ^ 23)) = finP P x e := by
  obtain ⟨-, h2⟩ := log2_bounds hx
  have hlt : x.toNat * 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos k))
      (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega))
  have hsh : (x <<< k).toNat = x.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt]
  unfold finP
  rw [hsh, log2_mul_pow hx]
  have hj : P - (Nat.log2 x.toNat + k) + k = P - Nat.log2 x.toNat := by omega
  have ha : x <<< k <<< (P - (Nat.log2 x.toNat + k)) = x <<< (P - Nat.log2 x.toNat) := by
    rw [← BitVec.shiftLeft_add, Nat.add_comm, hj]
  have hb : e - BitVec.ofNat 64 (k * 2 ^ 23) - BitVec.ofNat 64 ((P - (Nat.log2 x.toNat + k)) * 2 ^ 23) =
      e - BitVec.ofNat 64 ((P - Nat.log2 x.toNat) * 2 ^ 23) := by
    rw [BitVec.sub_sub, ← BitVec.ofNat_add, ← Nat.add_mul, Nat.add_comm k, hj]
  rw [ha, hb]

/-- `e + (2^64 - c)` is `e - c`. -/
theorem add_neg_eq_sub (e : BitVec 64) (c : Nat) (hc : c < 2 ^ 64) :
    e + BitVec.ofNat 64 (2 ^ 64 - c) = e - BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- One step: below `2^t` (`t + k = P + 1`), shift by `k` and lower `e`; the next stage
normalizes inputs from `2^t`. -/
theorem stepP {P : Nat} {S : BitVec 64 → BitVec 64 → BitVec 64} {k t : Nat} (htk : t + k = P + 1)
    (hkt : k ≤ t) (hk : 0 < k) (hP : P < 64)
    (hS : ∀ x e, 2 ^ t ≤ x.toNat → x.toNat < 2 ^ (P + 1) → S x e = finP P x e)
    (x e : BitVec 64) (h1 : 2 ^ (t - k) ≤ x.toNat) (h2 : x.toNat < 2 ^ (P + 1)) :
    (if BitVec.ofNat 64 (2 ^ t - 1) < x then S x e
     else S (x <<< k) (e + BitVec.ofNat 64 (2 ^ 64 - k * 2 ^ 23))) = finP P x e := by
  have ht : 2 ^ t - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _)
    (Nat.pow_lt_pow_right (by decide) (by omega))
  have hpt := Nat.two_pow_pos t
  have hc' : BitVec.ofNat 64 (2 ^ t - 1) < x ↔ 2 ^ t - 1 < x.toNat := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
  have hk23 : k * 2 ^ 23 < 2 ^ 64 := by
    have : k * 2 ^ 23 < 64 * 2 ^ 23 := Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
    omega
  by_cases hc : BitVec.ofNat 64 (2 ^ t - 1) < x
  · simp only [hc, ↓reduceIte]; exact hS x e (by have := hc'.1 hc; omega) h2
  · simp only [hc, ↓reduceIte]
    rw [add_neg_eq_sub _ _ hk23]
    have := mt hc'.2 hc
    have hx : x.toNat ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h1)
    have hlt : x.toNat < 2 ^ t := by omega
    have hlog : Nat.log2 x.toNat < t := (Nat.log2_lt hx).2 hlt
    have hkt' : 2 ^ t * 2 ^ k = 2 ^ (P + 1) := by rw [← Nat.pow_add, htk]
    have hlo : 2 ^ (t - k) * 2 ^ k = 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
    have hP1 : 2 ^ (P + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    have hsh : (x <<< k).toNat = x.toNat * 2 ^ k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      calc x.toNat * 2 ^ k < 2 ^ t * 2 ^ k := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k)
        _ = 2 ^ (P + 1) := hkt'
        _ ≤ 2 ^ 64 := hP1
    rw [hS _ _ (by rw [hsh, ← hlo]; exact Nat.mul_le_mul_right _ h1)
      (by rw [hsh, ← hkt']; exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos k))]
    exact finP_shift P x e k hx (by omega) hP

/-- `finP` as a number, for `0 < x < 2^(P+1)`, `24 ≤ P ≤ 62`, `e ≥ (P - L)·2^23`. -/
theorem finP_toNat (P : Nat) (x e : BitVec 64) (hx : x.toNat ≠ 0) (h2 : x.toNat < 2 ^ (P + 1))
    (hP : 24 ≤ P) (hP' : P ≤ 62) (he : (P - Nat.log2 x.toNat) * 2 ^ 23 ≤ e.toNat) :
    (finP P x e).toNat = (e.toNat - (P - Nat.log2 x.toNat) * 2 ^ 23 +
      shiftRightRNE (x.toNat * 2 ^ (P - Nat.log2 x.toNat)) (P - 23)) % 2 ^ 64 := by
  obtain ⟨h1, hb⟩ := log2_bounds hx
  have hL : Nat.log2 x.toNat ≤ P := Nat.le_of_lt_succ ((Nat.log2_lt hx).2 h2)
  generalize hLd : Nat.log2 x.toNat = L at *
  have hN2 : x.toNat * 2 ^ (P - L) < 2 ^ (P + 1) := by
    calc x.toNat * 2 ^ (P - L) < 2 ^ (L + 1) * 2 ^ (P - L) :=
          Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)
      _ = 2 ^ (P + 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hP63 : 2 ^ (P + 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsh : (x <<< (P - L)).toNat = x.toNat * 2 ^ (P - L) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show x.toNat * 2 ^ (P - L) < 2 ^ 64 by omega)]
  generalize hN : x.toNat * 2 ^ (P - L) = N at hN2 hsh
  have hsub : (e - BitVec.ofNat 64 ((P - L) * 2 ^ 23)).toNat = e.toNat - (P - L) * 2 ^ 23 := by
    have := e.isLt
    have hc : (P - L) * 2 ^ 23 < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
    omega
  have hlsb : ((x <<< (P - L) >>> (P - 23)) &&& 1#64).toNat = N / 2 ^ (P - 23) % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hsh, Nat.shiftRight_eq_div_pow,
      show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hh : 2 ^ (P - 24) - 1 < 2 ^ 38 := by
    have : 2 ^ (P - 24) ≤ 2 ^ 38 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hrne := rne_add N (P - 23) (by omega)
  rw [show P - 23 - 1 = P - 24 by omega] at hrne
  unfold finP tailP
  rw [hLd, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, hsh,
    hlsb, BitVec.toNat_ofNat, hsub, Nat.shiftRight_eq_div_pow]
  have hl2 : N / 2 ^ (P - 23) % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (show 2 ^ (P - 24) - 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show N + N / 2 ^ (P - 23) % 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show N + N / 2 ^ (P - 23) % 2 + (2 ^ (P - 24) - 1) < 2 ^ 64 by omega),
    show N + N / 2 ^ (P - 23) % 2 + (2 ^ (P - 24) - 1) = N + (2 ^ (P - 24) - 1) + N / 2 ^ (P - 23) % 2 by omega,
    hrne]
  omega

/-! ## One stage at a time, in the forms the symbolic run leaves -/

theorem n32Bits_hi {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : 0xffff#64 < x) :
    n32Bits z x e = n32S8 z x e := by rw [n32Bits, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem n32Bits_lo {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0xffff#64) :
    n32Bits z x e = n32S8 z (x <<< 16) (e + 0xfffffffff8000000#64) := by
  rw [n32Bits, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h))]
theorem n32S8_hi {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : 0xffffff#64 < x) :
    n32S8 z x e = n32S4 z x e := by rw [n32S8, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem n32S8_lo {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0xffffff#64) :
    n32S8 z x e = n32S4 z (x <<< 8) (e + 0xfffffffffc000000#64) := by
  rw [n32S8, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h))]
theorem n32S4_hi {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : 0xfffffff#64 < x) :
    n32S4 z x e = n32S2 z x e := by rw [n32S4, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem n32S4_lo {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0xfffffff#64) :
    n32S4 z x e = n32S2 z (x <<< 4) (e + 0xfffffffffe000000#64) := by
  rw [n32S4, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h))]
theorem n32S2_hi {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : 0x3fffffff#64 < x) :
    n32S2 z x e = n32S1 z x e := by rw [n32S2, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem n32S2_lo {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0x3fffffff#64) :
    n32S2 z x e = n32S1 z (x <<< 2) (e + 0xffffffffff000000#64) := by
  rw [n32S2, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h))]
theorem n32S1_hi {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : 0x7fffffff#64 < x) :
    n32S1 z x e = ((x + ((x >>> 8) &&& 1#64) + 127#64) >>> 8) + e := by
  rw [n32S1, ite_eq_left_of_eq_true _ _ (eq_true h), n32Tail]
theorem n32S1_zero {x : BitVec 64} (e : BitVec 64) (h : x = 0#64) : n32S1 true x e = 0#64 := by
  subst h; rfl
theorem n32S1_lo {z : Bool} {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0x7fffffff#64)
    (h0 : ¬ x = 0#64) :
    n32S1 z x e = (((x <<< 1) + (((x <<< 1) >>> 8) &&& 1#64) + 127#64) >>> 8) +
      (e + 0xffffffffff800000#64) := by
  rw [n32S1, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h0 h'.2)), n32Tail]
/-- Without the zero test (`n32S1 false`), the same. -/
theorem n32S1_lo' {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0x7fffffff#64) :
    n32S1 false x e = (((x <<< 1) + (((x <<< 1) >>> 8) &&& 1#64) + 127#64) >>> 8) +
      (e + 0xffffffffff800000#64) := by
  rw [n32S1, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)),
    ite_eq_right_of_eq_false _ _ (eq_false (fun h' => Bool.false_ne_true h'.1)), n32Tail]

end Builtins.Float

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_bounds log2_eq_of_bounds shiftRightRNE_le)

/-! ## `u32_bits` normalizes and rounds -/

theorem n32S1_eq (z : Bool) (x e : BitVec 64) (h1 : 2 ^ 30 ≤ x.toNat) (h2 : x.toNat < 2 ^ 32) :
    n32S1 z x e = finP 31 x e := by
  have hx : x.toNat ≠ 0 := by omega
  have hx' : x ≠ 0#64 := fun h => hx (by simp [h])
  unfold n32S1 finP
  by_cases hc : 0x7fffffff#64 < x
  · have : 0x7fffffff < x.toNat := hc
    simp only [hc, ↓reduceIte]
    rw [log2_eq_of_bounds (L := 31) (by omega) h2]
    simp only [Nat.sub_self, BitVec.shiftLeft_zero, Nat.zero_mul, BitVec.sub_zero]
    rfl
  · have : ¬ 0x7fffffff < x.toNat := hc
    simp only [hc, hx', and_false, ↓reduceIte]
    rw [log2_eq_of_bounds (L := 30) h1 (by omega)]
    rw [show (0xffffffffff800000#64) = BitVec.ofNat 64 (2 ^ 64 - 1 * 2 ^ 23) from rfl,
      add_neg_eq_sub _ _ (by decide)]
    rfl

theorem n32S2_eq (z : Bool) (x e : BitVec 64) (h1 : 2 ^ 28 ≤ x.toNat) (h2 : x.toNat < 2 ^ 32) :
    n32S2 z x e = finP 31 x e :=
  stepP (P := 31) (k := 2) (t := 30) rfl (by decide) (by decide) (by decide) (n32S1_eq z) x e h1 h2

theorem n32S4_eq (z : Bool) (x e : BitVec 64) (h1 : 2 ^ 24 ≤ x.toNat) (h2 : x.toNat < 2 ^ 32) :
    n32S4 z x e = finP 31 x e :=
  stepP (P := 31) (k := 4) (t := 28) rfl (by decide) (by decide) (by decide) (n32S2_eq z) x e h1 h2

theorem n32S8_eq (z : Bool) (x e : BitVec 64) (h1 : 2 ^ 16 ≤ x.toNat) (h2 : x.toNat < 2 ^ 32) :
    n32S8 z x e = finP 31 x e :=
  stepP (P := 31) (k := 8) (t := 24) rfl (by decide) (by decide) (by decide) (n32S4_eq z) x e h1 h2

theorem n32Bits_eq (z : Bool) (x e : BitVec 64) (h1 : 1 ≤ x.toNat) (h2 : x.toNat < 2 ^ 32) :
    n32Bits z x e = finP 31 x e :=
  stepP (P := 31) (k := 16) (t := 16) rfl (by decide) (by decide) (by decide) (n32S8_eq z) x e h1 h2

theorem n32Bits_zero (e : BitVec 64) : n32Bits true 0 e = 0 := by
  simp [n32Bits, n32S8, n32S4, n32S2, n32S1]

/-- The f32 result as a register: `BitVec.ofNat 32 n` zero-extended, `n < 2^32`. -/
theorem setWidth_ofNat32 (n : Nat) (h : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

/-- `u32_bits` from the exponent field `157` under the sign `s` (`e = signBit s + 157·2^23`)
is the model's rounding of `±x`, for `0 < x < 2^32`. -/
theorem n32Bits_val (z s : Bool) (x e : BitVec 64)
    (he : e.toNat = Binary32.signBit s + 157 * 2 ^ 23)
    (h0 : x.toNat ≠ 0) (h : x.toNat < 2 ^ 32) :
    n32Bits z x e = (Binary32.roundExact s x.toNat 0).setWidth 64 := by
  have hL : Nat.log2 x.toNat < 32 := (Nat.log2_lt h0).2 h
  have hsb : Binary32.signBit s ≤ 2 ^ 31 := by unfold Binary32.signBit; split <;> omega
  rw [n32Bits_eq z _ _ (by omega) h, roundExact32_int s _ 31 h0 (by omega) (by decide) (by omega)]
  have hb := shiftRightRNE_le (x.toNat * 2 ^ (31 - Nat.log2 x.toNat)) (31 - 23)
  have hq : x.toNat * 2 ^ (31 - Nat.log2 x.toNat) / 2 ^ (31 - 23) < 2 ^ 24 := by
    obtain ⟨-, hb2⟩ := log2_bounds h0
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc _ < 2 ^ (Nat.log2 x.toNat + 1) * 2 ^ (31 - Nat.log2 x.toNat) :=
          Nat.mul_lt_mul_of_pos_right hb2 (Nat.two_pow_pos _)
      _ = 2 ^ 24 * 2 ^ (31 - 23) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hlt : Binary32.signBit s + ((Nat.log2 x.toNat + 126) * 2 ^ 23 +
      shiftRightRNE (x.toNat * 2 ^ (31 - Nat.log2 x.toNat)) (31 - 23)) < 2 ^ 32 := by omega
  rw [setWidth_ofNat32 _ hlt]
  apply BitVec.eq_of_toNat_eq
  rw [finP_toNat 31 x e h0 (by omega) (by decide) (by decide) (by omega), he, BitVec.toNat_ofNat]
  generalize shiftRightRNE (x.toNat * 2 ^ (31 - Nat.log2 x.toNat)) (31 - 23) = r at hb hlt ⊢
  generalize Nat.log2 x.toNat = L at hL hb hq hlt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Builtins.Float

namespace Builtins.Float

open Ieee754

/-- `(x << 32) >> 32` is the low half, zero-extended. -/
theorem zext32_toNat' (x : BitVec 64) : ((x <<< 32) >>> 32).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_right,
    Nat.mul_div_cancel _ (by decide)]

/-- `u32_bits` of a register `x < 2^32`, unsigned: the model's `ofNat32` of its low half. -/
theorem n32Bits_unsigned (x : BitVec 64) (h : x.toNat < 2 ^ 32) :
    n32Bits true x 1317011456#64 = (Binary32.ofNat32 (x.setWidth 32)).setWidth 64 := by
  have hw : (x.setWidth 32).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]
  unfold Binary32.ofNat32
  rw [hw]
  by_cases h0 : x.toNat = 0
  · have : x = 0#64 := BitVec.eq_of_toNat_eq h0
    subst this
    decide
  · exact n32Bits_val true false x _ rfl h0 h

end Builtins.Float

/-! ## `u64_bits`: the upper binary search (to bit 62) and the halving (from `2^63`) -/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE log2_bounds log2_eq_of_bounds shiftRightRNE_le)

/-- The end of the upper search: round off the 39 low bits of `x` (normalized to
`[2^62, 2^63)`) and add the exponent field `e`. -/
def n64Tail (x e : BitVec 64) : BitVec 64 :=
  ((x + ((x >>> 39) &&& 1#64) + 0x3fffffffff#64) >>> 39) + e

def n64S1 (x e : BitVec 64) : BitVec 64 :=
  if 0x3fffffffffffffff#64 < x then n64Tail x e
  else n64Tail (x <<< 1) (e + 0xffffffffff800000#64)

def n64S2 (x e : BitVec 64) : BitVec 64 :=
  if 0x1fffffffffffffff#64 < x then n64S1 x e else n64S1 (x <<< 2) (e + 0xffffffffff000000#64)

def n64S4 (x e : BitVec 64) : BitVec 64 :=
  if 0x7ffffffffffffff#64 < x then n64S2 x e else n64S2 (x <<< 4) (e + 0xfffffffffe000000#64)

def n64S8 (x e : BitVec 64) : BitVec 64 :=
  if 0x7fffffffffffff#64 < x then n64S4 x e else n64S4 (x <<< 8) (e + 0xfffffffffc000000#64)

/-- The upper binary search of `u64_bits`, normalizing `2^31 ≤ x < 2^63` to bit 62, then
`n64Tail`. -/
def n64Bits (x e : BitVec 64) : BitVec 64 :=
  if 0x7fffffffffff#64 < x then n64S8 x e else n64S8 (x <<< 16) (e + 0xfffffffff8000000#64)

/-- From `2^63`: halve `x`, keeping the dropped bit as a sticky bit, round off 39 bits (the
kept lsb, bit 39 of the halved value, is bit 40 of `x`), and add the exponent field `e`. -/
def n64Half (x e : BitVec 64) : BitVec 64 :=
  ((((x >>> 1) ||| (x &&& 1#64)) + ((x >>> 40) &&& 1#64) + 0x3fffffffff#64) >>> 39) + e

theorem n64S8_hi {x : BitVec 64} (e : BitVec 64) (h : 0x7fffffffffffff#64 < x) :
    n64S8 x e = n64S4 x e := by rw [n64S8, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem n64S8_lo {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0x7fffffffffffff#64) :
    n64S8 x e = n64S4 (x <<< 8) (e + 0xfffffffffc000000#64) := by
  rw [n64S8, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h))]
theorem n64S4_hi {x : BitVec 64} (e : BitVec 64) (h : 0x7ffffffffffffff#64 < x) :
    n64S4 x e = n64S2 x e := by rw [n64S4, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem n64S4_lo {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0x7ffffffffffffff#64) :
    n64S4 x e = n64S2 (x <<< 4) (e + 0xfffffffffe000000#64) := by
  rw [n64S4, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h))]
theorem n64S2_hi {x : BitVec 64} (e : BitVec 64) (h : 0x1fffffffffffffff#64 < x) :
    n64S2 x e = n64S1 x e := by rw [n64S2, ite_eq_left_of_eq_true _ _ (eq_true h)]
theorem n64S2_lo {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0x1fffffffffffffff#64) :
    n64S2 x e = n64S1 (x <<< 2) (e + 0xffffffffff000000#64) := by
  rw [n64S2, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h))]
theorem n64S1_hi {x : BitVec 64} (e : BitVec 64) (h : 0x3fffffffffffffff#64 < x) :
    n64S1 x e = ((x + ((x >>> 39) &&& 1#64) + 0x3fffffffff#64) >>> 39) + e := by
  rw [n64S1, ite_eq_left_of_eq_true _ _ (eq_true h), n64Tail]
theorem n64S1_lo {x : BitVec 64} (e : BitVec 64) (h : x ≤ 0x3fffffffffffffff#64) :
    n64S1 x e = (((x <<< 1) + (((x <<< 1) >>> 39) &&& 1#64) + 0x3fffffffff#64) >>> 39) +
      (e + 0xffffffffff800000#64) := by
  rw [n64S1, ite_eq_right_of_eq_false _ _ (eq_false (BitVec.not_lt.2 h)), n64Tail]

theorem n64S1_eq (x e : BitVec 64) (h1 : 2 ^ 61 ≤ x.toNat) (h2 : x.toNat < 2 ^ 63) :
    n64S1 x e = finP 62 x e := by
  unfold n64S1 finP
  by_cases hc : 0x3fffffffffffffff#64 < x
  · have : 0x3fffffffffffffff < x.toNat := hc
    simp only [hc, ↓reduceIte]
    rw [log2_eq_of_bounds (L := 62) (by omega) h2]
    simp only [Nat.sub_self, BitVec.shiftLeft_zero, Nat.zero_mul, BitVec.sub_zero]
    rfl
  · have : ¬ 0x3fffffffffffffff < x.toNat := hc
    simp only [hc, ↓reduceIte]
    rw [log2_eq_of_bounds (L := 61) h1 (by omega)]
    rw [show (0xffffffffff800000#64) = BitVec.ofNat 64 (2 ^ 64 - 1 * 2 ^ 23) from rfl,
      add_neg_eq_sub _ _ (by decide)]
    rfl

theorem n64S2_eq (x e : BitVec 64) (h1 : 2 ^ 59 ≤ x.toNat) (h2 : x.toNat < 2 ^ 63) :
    n64S2 x e = finP 62 x e :=
  stepP (P := 62) (k := 2) (t := 61) rfl (by decide) (by decide) (by decide) n64S1_eq x e h1 h2

theorem n64S4_eq (x e : BitVec 64) (h1 : 2 ^ 55 ≤ x.toNat) (h2 : x.toNat < 2 ^ 63) :
    n64S4 x e = finP 62 x e :=
  stepP (P := 62) (k := 4) (t := 59) rfl (by decide) (by decide) (by decide) n64S2_eq x e h1 h2

theorem n64S8_eq (x e : BitVec 64) (h1 : 2 ^ 47 ≤ x.toNat) (h2 : x.toNat < 2 ^ 63) :
    n64S8 x e = finP 62 x e :=
  stepP (P := 62) (k := 8) (t := 55) rfl (by decide) (by decide) (by decide) n64S4_eq x e h1 h2

theorem n64Bits_eq (x e : BitVec 64) (h1 : 2 ^ 31 ≤ x.toNat) (h2 : x.toNat < 2 ^ 63) :
    n64Bits x e = finP 62 x e :=
  stepP (P := 62) (k := 16) (t := 47) rfl (by decide) (by decide) (by decide) n64S8_eq x e h1 h2

/-- The upper search from the exponent field `188` under the sign `s` is the model's
rounding of `±x`, for `2^31 ≤ x < 2^63`. -/
theorem n64Bits_val (s : Bool) (x e : BitVec 64)
    (he : e.toNat = Binary32.signBit s + 188 * 2 ^ 23)
    (h1 : 2 ^ 31 ≤ x.toNat) (h : x.toNat < 2 ^ 63) :
    n64Bits x e = (Binary32.roundExact s x.toNat 0).setWidth 64 := by
  have h0 : x.toNat ≠ 0 := by omega
  have hL : Nat.log2 x.toNat < 63 := (Nat.log2_lt h0).2 h
  have hL31 : 31 ≤ Nat.log2 x.toNat := (Nat.le_log2 h0).2 h1
  have hsb : Binary32.signBit s ≤ 2 ^ 31 := by unfold Binary32.signBit; split <;> omega
  rw [n64Bits_eq _ _ h1 h, roundExact32_int s _ 62 h0 (by omega) (by decide) (by omega)]
  have hb := shiftRightRNE_le (x.toNat * 2 ^ (62 - Nat.log2 x.toNat)) (62 - 23)
  have hq : x.toNat * 2 ^ (62 - Nat.log2 x.toNat) / 2 ^ (62 - 23) < 2 ^ 24 := by
    obtain ⟨-, hb2⟩ := log2_bounds h0
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    calc _ < 2 ^ (Nat.log2 x.toNat + 1) * 2 ^ (62 - Nat.log2 x.toNat) :=
          Nat.mul_lt_mul_of_pos_right hb2 (Nat.two_pow_pos _)
      _ = 2 ^ 24 * 2 ^ (62 - 23) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  have hlt : Binary32.signBit s + ((Nat.log2 x.toNat + 126) * 2 ^ 23 +
      shiftRightRNE (x.toNat * 2 ^ (62 - Nat.log2 x.toNat)) (62 - 23)) < 2 ^ 32 := by omega
  rw [setWidth_ofNat32 _ hlt]
  apply BitVec.eq_of_toNat_eq
  rw [finP_toNat 62 x e h0 (by omega) (by decide) (by decide) (by omega), he, BitVec.toNat_ofNat]
  generalize shiftRightRNE (x.toNat * 2 ^ (62 - Nat.log2 x.toNat)) (62 - 23) = r at hb hlt ⊢
  generalize Nat.log2 x.toNat = L at hL hL31 hb hq hlt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- `n ||| 1` adds one to an even `n`. -/
theorem or_one_eq (n : Nat) : n ||| 1 = n + (1 - n % 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or]
  have h := Nat.div_add_mod n 2
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · rw [h0, show n + (1 - 0) = 2 * (n / 2) + 1 by omega]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp only [show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.or_false]
      congr 1; omega
  · rw [h0, show n + (1 - 1) = n by omega]
    cases i with
    | zero => simp [Nat.testBit_zero, h0]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      simp only [show (1 : Nat) / 2 = 0 by decide, Nat.zero_testBit, Bool.or_false]

/-- The halved value `x/2 | x mod 2`: `x/2`, plus one if `x` is odd and `x/2` even. -/
theorem half_cases (x : Nat) :
    (x % 2 = 1 ∧ x / 2 % 2 = 0 ∧ x / 2 ||| x % 2 = x / 2 + 1) ∨
      (¬ (x % 2 = 1 ∧ x / 2 % 2 = 0) ∧ x / 2 ||| x % 2 = x / 2) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · right; rw [h, Nat.or_zero]; omega
  · rw [h, or_one_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2) with h' | h'
    · left; omega
    · right; omega

/-- The halving keeps the rounding: `(x/2 | x mod 2)` rounded off at 39 bits is `x`
rounded off at 40 (the dropped bit is far below the rounding point). -/
theorem rne_half (x : Nat) :
    shiftRightRNE (x / 2 ||| x % 2) 39 = shiftRightRNE x 40 := by
  rw [Binary64.shiftRightRNE_eq_add _ (by decide), Binary64.shiftRightRNE_eq_add _ (by decide)]
  simp only [Nat.reduceSub, Nat.reducePow]
  rcases half_cases x with ⟨h1, h2, hy⟩ | ⟨hn, hy⟩ <;> rw [hy] <;>
    (try simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]) <;> split <;> split <;> omega

/-- The halving path from the exponent field `189` under the sign `s` is the model's
rounding of `±x`, for `2^63 ≤ x`. -/
theorem n64Half_val (s : Bool) (x e : BitVec 64)
    (he : e.toNat = Binary32.signBit s + 189 * 2 ^ 23) (h1 : 2 ^ 63 ≤ x.toNat) :
    n64Half x e = (Binary32.roundExact s x.toNat 0).setWidth 64 := by
  have hx := x.isLt
  have h0 : x.toNat ≠ 0 := by omega
  have hL : Nat.log2 x.toNat = 63 := log2_eq_of_bounds h1 hx
  have hsb : Binary32.signBit s ≤ 2 ^ 31 := by unfold Binary32.signBit; split <;> omega
  rw [roundExact32_int s _ 63 h0 (by omega) (by decide) (by omega), hL]
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.reduceSub]
  have hb := shiftRightRNE_le x.toNat 40
  have hq : x.toNat / 2 ^ 40 < 2 ^ 24 := by omega
  rw [setWidth_ofNat32 _ (by omega)]
  apply BitVec.eq_of_toNat_eq
  have hy : ((x >>> 1) ||| (x &&& 1#64)).toNat = x.toNat / 2 ||| x.toNat % 2 := by
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_and, Nat.shiftRight_eq_div_pow,
      show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hrne := rne_add (x.toNat / 2 ||| x.toNat % 2) 39 (by decide)
  simp only [Nat.reduceSub] at hrne
  rw [rne_half] at hrne
  have hlsb : ((x >>> 40) &&& 1#64).toNat = x.toNat / 2 ^ 40 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have hcase := half_cases x.toNat
  generalize x.toNat / 2 ||| x.toNat % 2 = y at hy hrne hcase
  have hy1 : y / 2 ^ 39 = x.toNat / 2 ^ 40 := by
    simp only [Nat.reducePow]
    rcases hcase with ⟨h1, h2, rfl⟩ | ⟨-, rfl⟩ <;> omega
  have hy2 : y < 2 ^ 63 := by
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, rfl⟩ <;> omega
  rw [hy1] at hrne
  unfold n64Half
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, hy, hlsb,
    he, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show y + x.toNat / 2 ^ 40 % 2 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show y + x.toNat / 2 ^ 40 % 2 + 0x3fffffffff % 2 ^ 64 < 2 ^ 64 by omega),
    show y + x.toNat / 2 ^ 40 % 2 + 0x3fffffffff % 2 ^ 64 =
      y + (2 ^ 38 - 1) + x.toNat / 2 ^ 40 % 2 by omega, hrne, BitVec.toNat_ofNat]
  omega

end Builtins.Float
