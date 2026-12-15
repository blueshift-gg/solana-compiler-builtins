import Builtins.Float.Mulsf3.Impl
import Builtins.Float.Mulsf3.Round
import Builtins.Float.CmpSf

/-!
# `__mulsf3`: the packing stages of the transcription

`mulsfFin_hot` and `mulsfFin_sub`: from the normalized significand product `P` (in
`[2^47, 2^48)`, in a register), the exponent sum `E` (an integer the register holds modulo
`2^64`) and the sign register, `mulsfFin` with either out-of-range stage (`mulsfHotHT` for
two normal operands, `E ≥ 0`; `mulsfSubHT` for a subnormal one, `E ≤ 254`) is
zero-extended, and its low half is `Binary32.roundExact s P (E - 299)`. The pieces:
`mulsfRnd` is `shiftRightRNE P 24` (`rne_add`), `mulsfSub` is `shiftRightRNE P (24 + s)`
(`mulsf_sticky`), and the packing adds the fields (`toNat_or_bit31`).
-/

namespace Builtins.Float

open Ieee754
open Ieee754.Binary64 (shiftRightRNE)

theorem mulsf_toNat_shr (x n : BitVec 64) : (Muldf3.shr x n).toNat = x.toNat / 2 ^ (n.toNat % 64) := by
  rw [Muldf3.shr, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem mulsf_toNat_shl (x n : BitVec 64) :
    (Muldf3.shl x n).toNat = x.toNat * 2 ^ (n.toNat % 64) % 2 ^ 64 := by
  rw [Muldf3.shl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- `mulsfRnd` rounds off the low 24 bits, to nearest, ties to even. -/
theorem mulsfRnd_toNat (p : BitVec 64) (hp : p.toNat < 2 ^ 48) :
    (mulsfRnd p).toNat = shiftRightRNE p.toNat 24 := by
  have h := rne_add p.toNat 24 (by decide)
  rw [show 2 ^ (24 - 1) - 1 = 0x7fffff from rfl] at h
  rw [mulsfRnd, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    show (1#64).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (0x7fffff#64).toNat = 0x7fffff from rfl, ← h]
  have : p.toNat / 2 ^ 24 % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
  have e : ((p.toNat + p.toNat / 2 ^ 24 % 2 ^ 1) % 2 ^ 64 + 0x7fffff) % 2 ^ 64 =
      p.toNat + 0x7fffff + p.toNat / 2 ^ 24 % 2 := by
    rw [show (2 : Nat) ^ 1 = 2 from rfl]; omega
  rw [e]

/-- The sign register `sign` holds `signBit s`. -/
def MulsfSign (s : Bool) (sign : BitVec 64) : Prop := sign.toNat = Binary32.signBit s

theorem mulsf_signBit_le (s : Bool) : Binary32.signBit s = 0 ∨ Binary32.signBit s = 2 ^ 31 := by
  cases s <;> simp [Binary32.signBit]

/-- A register `r` with `r.toNat = signBit s + v`, `v ≤ 255 · 2^23` (a finite or infinite
result): zero-extended, its low half is `ofNat 32 (signBit s + v)`, not a NaN. -/
theorem mulsf_reg (s : Bool) (r : BitVec 64) (v : Nat) (hv : v ≤ 255 * 2 ^ 23)
    (hr : r.toNat = Binary32.signBit s + v) :
    r.toNat < 2 ^ 32 ∧ f32Arg r = BitVec.ofNat 32 (Binary32.signBit s + v) ∧
      Binary32.isNaN (f32Arg r) = false := by
  have := mulsf_signBit_le s
  refine ⟨by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_f32Arg, hr, BitVec.toNat_ofNat]
  · have h := isNaNSf_iff_bits (f32Arg r)
    rw [toNat_f32Arg, hr] at h
    cases hn : Binary32.isNaN (f32Arg r)
    · rfl
    · exact absurd (h.1 hn) (by omega)

/-- `v ||| sign` for `v < 2^31` is the sum. -/
theorem mulsf_or_sign (s : Bool) (v sign : BitVec 64) (hv : v.toNat < 2 ^ 31)
    (hs : MulsfSign s sign) : (v ||| sign).toNat = Binary32.signBit s + v.toNat := by
  have h := mulsf_signBit_le s
  rcases h with h | h
  · rw [toNat_or_bit31 v sign 0 hv (by rw [hs, h])]; omega
  · rw [toNat_or_bit31 v sign 1 hv (by rw [hs, h])]; omega

/-- `mulsfSub`: the sticky shift by `s ∈ [1, 24]` and the rounding, plus the sign. -/
theorem mulsfSub_toNat (sg : Bool) (p s sign : BitVec 64) (hp : p.toNat < 2 ^ 48)
    (hs1 : 1 ≤ s.toNat) (hs2 : s.toNat ≤ 24) (hsg : MulsfSign sg sign) :
    (mulsfSub p s sign).toNat = Binary32.signBit sg + shiftRightRNE p.toNat (24 + s.toNat) := by
  have hsm : s.toNat % 64 = s.toNat := by omega
  have hP := Nat.two_pow_pos s.toNat
  generalize hc : (if p = Muldf3.shl (Muldf3.shr p s) s then 0#64 else 1#64) = c
  have hcv : c.toNat = if p.toNat % 2 ^ s.toNat = 0 then 0 else 1 := by
    rw [← hc]
    have e : p = Muldf3.shl (Muldf3.shr p s) s ↔ p.toNat % 2 ^ s.toNat = 0 := by
      rw [← BitVec.toNat_inj, mulsf_toNat_shl, mulsf_toNat_shr, hsm,
        Nat.mod_eq_of_lt (show p.toNat / 2 ^ s.toNat * 2 ^ s.toNat < 2 ^ 64 by
          have := Nat.div_mul_le_self p.toNat (2 ^ s.toNat); omega)]
      have := Nat.div_add_mod p.toNat (2 ^ s.toNat)
      constructor <;> intro h
      · rw [Nat.mul_comm] at this; omega
      · rw [Nat.mul_comm] at this; omega
    by_cases h : p.toNat % 2 ^ s.toNat = 0
    · rw [ite_eq_left (e.2 h), ite_eq_left h]; rfl
    · rw [ite_eq_right (fun h' => h (e.1 h')), ite_eq_right h]; rfl
  have hc1 : c.toNat ≤ 1 := by rw [hcv]; split <;> omega
  have hH : (Muldf3.shr p s ||| c).toNat = p.toNat / 2 ^ s.toNat ||| c.toNat := by
    rw [BitVec.toNat_or, mulsf_toNat_shr, hsm]
  -- `(h ||| c) / 2^24 = h / 2^24`
  have hq : (p.toNat / 2 ^ s.toNat ||| c.toNat) / 2 ^ 24 = p.toNat / 2 ^ s.toNat / 2 ^ 24 := by
    rcases (show c.toNat = 0 ∨ c.toNat = 1 by omega) with h | h
    · rw [h, Nat.or_zero]
    · rw [h, mulsf_or_one]
      rw [show (2 : Nat) ^ 24 = 2 * 2 ^ 23 from rfl, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul (p.toNat / 2 ^ s.toNat)]
      congr 1; omega
  have hlt : p.toNat / 2 ^ s.toNat ||| c.toNat < 2 ^ 48 := by
    rcases (show c.toNat = 0 ∨ c.toNat = 1 by omega) with h | h
    · rw [h, Nat.or_zero]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hp
    · rw [h, mulsf_or_one]
      have h2 : 2 ≤ 2 ^ s.toNat := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hs1; simpa using this
      have : p.toNat / 2 ^ s.toNat ≤ p.toNat / 2 := Nat.div_le_div_left h2 (by decide)
      omega
  have hr := rne_add (p.toNat / 2 ^ s.toNat ||| c.toNat) 24 (by decide)
  rw [show 2 ^ (24 - 1) - 1 = 0x7fffff from rfl, mulsf_sticky p.toNat s.toNat c.toNat hs1 hcv,
    hq] at hr
  -- the rounded value is at most `2^24`, below the sign bit
  have hb := Binary64.shiftRightRNE_le p.toNat (24 + s.toNat)
  have hb2 : p.toNat / 2 ^ (24 + s.toNat) < 2 ^ 24 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega))
  have hsgn := mulsf_signBit_le sg
  unfold mulsfSub
  rw [hc, BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    mulsf_toNat_shr, hsm, hH, show (1#64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0x7fffff#64).toNat = 0x7fffff from rfl, hsg]
  have e1 : p.toNat / 2 ^ s.toNat / 2 ^ 24 % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
  have e2 : (p.toNat / 2 ^ s.toNat / 2 ^ 24 % 2 ^ 1 +
      (p.toNat / 2 ^ s.toNat ||| c.toNat)) % 2 ^ 64 =
      (p.toNat / 2 ^ s.toNat ||| c.toNat) + p.toNat / 2 ^ s.toNat / 2 ^ 24 % 2 := by
    rw [show (2 : Nat) ^ 1 = 2 from rfl]; omega
  rw [e2, Nat.mod_eq_of_lt (by omega), ← hr]
  have : ((p.toNat / 2 ^ s.toNat ||| c.toNat) + 0x7fffff +
      (p.toNat / 2 ^ s.toNat ||| c.toNat) / 2 ^ 24 % 2) / 2 ^ 24 < 2 ^ 25 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  rw [← hq]
  omega

/-- `infBits` as a sum. -/
theorem mulsf_infBits (s : Bool) :
    Binary32.infBits s = BitVec.ofNat 32 (Binary32.signBit s + 255 * 2 ^ 23) := rfl

/-- The normal packing (`e + 30 .. e + 39`, `e + 126 .. e + 135`): `E - 126 ≤ 253`. -/
theorem mulsf_pack (sg : Bool) (E p sign : BitVec 64) (Ei : Nat) (hE : E.toNat = Ei)
    (h1 : 126 ≤ Ei) (h2 : Ei ≤ 379) (hp1 : 2 ^ 47 ≤ p.toNat) (hp2 : p.toNat < 2 ^ 48)
    (hs : MulsfSign sg sign) :
    ((((E + 0xffffffffffffff82#64) <<< 23) ||| sign) + mulsfRnd p).toNat < 2 ^ 32 ∧
      f32Arg ((((E + 0xffffffffffffff82#64) <<< 23) ||| sign) + mulsfRnd p) =
        Binary32.roundExact sg p.toNat ((Ei : Int) - 299) ∧
      Binary32.isNaN (f32Arg ((((E + 0xffffffffffffff82#64) <<< 23) ||| sign) + mulsfRnd p)) =
        false := by
  have he : (E + 0xffffffffffffff82#64).toNat = Ei - 126 := by
    rw [BitVec.toNat_add, hE, show (0xffffffffffffff82#64).toNat = 2 ^ 64 - 126 from rfl]; omega
  have hsh : ((E + 0xffffffffffffff82#64) <<< 23).toNat = (Ei - 126) * 2 ^ 23 := by
    rw [BitVec.toNat_shiftLeft, he, Nat.shiftLeft_eq]; omega
  have hor := mulsf_or_sign sg _ sign (by rw [hsh]; omega) hs
  rw [hsh] at hor
  have hr := mulsfRnd_toNat p (by omega)
  have r1 := Binary64.shiftRightRNE_ge p.toNat 24
  have r2 := Binary64.shiftRightRNE_le p.toNat 24
  have hq1 : 2 ^ 23 ≤ p.toNat / 2 ^ 24 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
  have hq2 : p.toNat / 2 ^ 24 < 2 ^ 24 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by omega)
  have hsgn := mulsf_signBit_le sg
  have hv : ((((E + 0xffffffffffffff82#64) <<< 23) ||| sign) + mulsfRnd p).toNat =
      Binary32.signBit sg + ((Ei - 126) * 2 ^ 23 + shiftRightRNE p.toNat 24) := by
    rw [BitVec.toNat_add, hor, hr]; omega
  obtain ⟨g1, g2, g3⟩ := mulsf_reg sg _ _ (by omega) hv
  refine ⟨g1, ?_, g3⟩
  rw [g2, mulsf_round_normal sg p.toNat Ei hp1 hp2 (by omega),
    show ((Ei : Int) - 126).toNat = Ei - 126 by omega]
  split
  · rw [mulsf_infBits]; exact congrArg (BitVec.ofNat 32) (by omega)
  · rfl

/-- `mulsfFin` with `mulsfHotHT` (two normal operands: `E = ea + eb - 2 + t ≤ 509`). -/
theorem mulsfFin_hot (sg : Bool) (E p sign : BitVec 64) (Ei : Nat) (hE : E.toNat = Ei)
    (hEi : Ei ≤ 509) (hp1 : 2 ^ 47 ≤ p.toNat) (hp2 : p.toNat < 2 ^ 48)
    (hs : MulsfSign sg sign) :
    (mulsfFin mulsfHotHT E p sign).toNat < 2 ^ 32 ∧
      f32Arg (mulsfFin mulsfHotHT E p sign) = Binary32.roundExact sg p.toNat ((Ei : Int) - 299) ∧
      Binary32.isNaN (f32Arg (mulsfFin mulsfHotHT E p sign)) = false := by
  have hsgn := mulsf_signBit_le sg
  unfold mulsfFin
  have he : (E + 0xffffffffffffff82#64).toNat = (Ei + (2 ^ 64 - 126)) % 2 ^ 64 := by
    rw [BitVec.toNat_add, hE, show (0xffffffffffffff82#64).toNat = 2 ^ 64 - 126 from rfl]
  by_cases hc : 0xfd#64 < E + 0xffffffffffffff82#64
  · rw [ite_eq_left hc]
    rw [BitVec.lt_def, he, show (0xfd#64).toNat = 253 from rfl] at hc
    unfold mulsfHotHT
    by_cases ho : 0x7d#64 < E
    · -- `E ≥ 380`: `±∞`
      rw [ite_eq_left ho]
      rw [BitVec.lt_def, hE, show (0x7d#64).toNat = 125 from rfl] at ho
      obtain ⟨g1, g2, g3⟩ := mulsf_reg sg (sign ||| 0x7f800000#64) (255 * 2 ^ 23) (by decide)
        (by rw [BitVec.or_comm, mulsf_or_sign sg _ sign (by decide) hs]; rfl)
      refine ⟨g1, ?_, g3⟩
      have r1 := Binary64.shiftRightRNE_ge p.toNat 24
      have hq1 : 2 ^ 23 ≤ p.toNat / 2 ^ 24 := (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
      rw [g2, mulsf_round_normal sg p.toNat Ei hp1 hp2 (by omega), ite_eq_left (by omega),
        mulsf_infBits]
    · rw [ite_eq_right ho]
      rw [BitVec.lt_def, hE, show (0x7d#64).toNat = 125 from rfl] at ho
      rw [mulsf_round_sub sg p.toNat Ei hp1 hp2 (by omega) (by omega)]
      by_cases hz : E < 0x66#64
      · -- `E < 102`: `±0`
        rw [ite_eq_left hz]
        rw [BitVec.lt_def, hE, show (0x66#64).toNat = 102 from rfl] at hz
        obtain ⟨g1, g2, g3⟩ := mulsf_reg sg sign 0 (by decide) (by rw [hs]; rfl)
        refine ⟨g1, ?_, g3⟩
        rw [g2, shiftRightRNE_small p.toNat _ (by omega) (Nat.lt_of_lt_of_le hp2
          (Nat.pow_le_pow_right (by decide) (by omega)))]
      · rw [ite_eq_right hz]
        rw [BitVec.lt_def, hE, show (0x66#64).toNat = 102 from rfl] at hz
        have hs' : (0x7e#64 - E).toNat = 126 - Ei := by
          rw [BitVec.toNat_sub, hE, show (0x7e#64).toNat = 126 from rfl]; omega
        have hv := mulsfSub_toNat sg p (0x7e#64 - E) sign hp2 (by omega) (by omega) hs
        rw [hs'] at hv
        have hb := Binary64.shiftRightRNE_le p.toNat (24 + (126 - Ei))
        have hb2 : p.toNat / 2 ^ (24 + (126 - Ei)) < 2 ^ 23 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hp2 (Nat.pow_le_pow_right (by decide) (by omega))
        obtain ⟨g1, g2, g3⟩ := mulsf_reg sg _ _ (by omega) hv
        refine ⟨g1, ?_, g3⟩
        rw [g2, show ((150 : Int) - Ei).toNat = 24 + (126 - Ei) by omega]
  · rw [ite_eq_right hc]
    rw [BitVec.lt_def, he, show (0xfd#64).toNat = 253 from rfl] at hc
    exact mulsf_pack sg E p sign Ei hE (by omega) (by omega) hp1 hp2 hs

/-- `mulsfFin` with `mulsfSubHT` (a subnormal operand: `E`, the register `E` modulo `2^64`,
is in `[-64, 254]`). -/
theorem mulsfFin_sub (sg : Bool) (E p sign : BitVec 64) (Ei : Int)
    (hE : (E.toNat : Int) = Ei % 2 ^ 64) (hlo : -64 ≤ Ei) (hhi : Ei ≤ 254)
    (hp1 : 2 ^ 47 ≤ p.toNat) (hp2 : p.toNat < 2 ^ 48) (hs : MulsfSign sg sign) :
    (mulsfFin mulsfSubHT E p sign).toNat < 2 ^ 32 ∧
      f32Arg (mulsfFin mulsfSubHT E p sign) = Binary32.roundExact sg p.toNat (Ei - 299) ∧
      Binary32.isNaN (f32Arg (mulsfFin mulsfSubHT E p sign)) = false := by
  have hsgn := mulsf_signBit_le sg
  have hEl := E.isLt
  unfold mulsfFin
  have he : (E + 0xffffffffffffff82#64).toNat = (E.toNat + (2 ^ 64 - 126)) % 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0xffffffffffffff82#64).toNat = 2 ^ 64 - 126 from rfl]
  by_cases hc : 0xfd#64 < E + 0xffffffffffffff82#64
  · rw [ite_eq_left hc]
    rw [BitVec.lt_def, he, show (0xfd#64).toNat = 253 from rfl] at hc
    have hneg : Ei < 126 := by omega
    unfold mulsfSubHT
    have ho : ¬ (0x7d#64).slt E := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond]
      simp only [show (0x7d#64).toNat = 125 from rfl]
      split <;> split <;> omega
    rw [ite_eq_right ho, mulsf_round_sub sg p.toNat Ei hp1 hp2 hneg (by omega)]
    have hs' : (0x7e#64 - E).toNat = (126 - Ei).toNat := by
      rw [BitVec.toNat_sub, show (0x7e#64).toNat = 126 from rfl]; omega
    by_cases hz : 0x18#64 < 0x7e#64 - E
    · -- `E < 102`: `±0`
      rw [ite_eq_left hz]
      rw [BitVec.lt_def, hs', show (0x18#64).toNat = 24 from rfl] at hz
      obtain ⟨g1, g2, g3⟩ := mulsf_reg sg sign 0 (by decide) (by rw [hs]; rfl)
      refine ⟨g1, ?_, g3⟩
      rw [g2, shiftRightRNE_small p.toNat _ (by omega) (Nat.lt_of_lt_of_le hp2
        (Nat.pow_le_pow_right (by decide) (by omega)))]
    · rw [ite_eq_right hz]
      rw [BitVec.lt_def, hs', show (0x18#64).toNat = 24 from rfl] at hz
      have hv := mulsfSub_toNat sg p (0x7e#64 - E) sign hp2 (by omega) (by omega) hs
      rw [hs'] at hv
      have hb := Binary64.shiftRightRNE_le p.toNat (24 + (126 - Ei).toNat)
      have hb2 : p.toNat / 2 ^ (24 + (126 - Ei).toNat) < 2 ^ 23 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hp2 (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨g1, g2, g3⟩ := mulsf_reg sg _ _ (by omega) hv
      refine ⟨g1, ?_, g3⟩
      rw [g2, show ((150 : Int) - Ei).toNat = 24 + (126 - Ei).toNat by omega]
  · rw [ite_eq_right hc]
    rw [BitVec.lt_def, he, show (0xfd#64).toNat = 253 from rfl] at hc
    have h := mulsf_pack sg E p sign E.toNat rfl (by omega) (by omega) hp1 hp2 hs
    rw [show ((E.toNat : Nat) : Int) = Ei by omega] at h
    exact h

end Builtins.Float
