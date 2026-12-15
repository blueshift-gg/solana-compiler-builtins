import Builtins.Umodti3.General
import Builtins.Udivti3.Mag

/-!
# `__umodti3` by its CU potentials, and on magnitudes of `i128` values (proved)

`satisfiesT`: the bytecode of `__umodti3` meets `specT`, which is `spec` with the bound
`T37` (`Builtins/Umodti3/Annot.lean`) instead of 253: what its CU potentials add up to on
each input. `T37` is at most 253 (`T37_le`, so `satisfies` is a weakening of it), and less
on the classes that cannot meet the costliest branches:

* `n_hi ≤ 2^63`: the 64-bit quotient path's first digit loop takes at most one correction
  (`kle1`, 3 CUs less); with `d_lo = 0`, none (`kle0`, 14 CUs less).
* `n_hi < 2^63`: the 64-bit quotient path needs `clz(d_hi) ≥ 34`, whose `clz` costs 1 less
  than `clz(d_hi) = 33` (`cz`, `h67`).
* `n = 2^127` with a remainder whose low word is 0 and `d_lo ≠ 0`: no costliest exit of the
  final correction (`costly_dl`, 5 CUs less).

`T37_le_uw` reads these off for the magnitudes `__modti3` passes (`n ≤ 2^127`): `T37` is at
most `251` minus one for each zero low word among `n`, `d` and the remainder, the three
negations of `__modti3` that cost one more on a zero low word (`Builtins/Modti3.lean`).

As in `Udivti3.satisfiesMag` (`Builtins/Udivti3/Mag.lean`), the cut points' obligations are
`satisfies`' own (`cutVC_of_pre`), and only the entry obligation is proved again
(`vc_entry_T`), against `T37`.
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Umodti3

/-- `spec` with the bound its potentials give on each input. -/
def specT : Spec := { spec with cuBound := T37 }

theorem T37_ge (s0 : State) : 240 ≤ T37 s0 := by unfold T37; omega

set_option maxHeartbeats 1000000 in
set_option Elab.async false in
/-- The entry obligation against `specT`: `vc_entry`'s paths, against `T37`. -/
theorem vc_entry_T : EntryVC Builtins.Generated.Code.umodti3.prog e₀ specT (ann e₀) := by
  vc_goal [specT, spec, ann]
  div_cut_entry [specT]
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; have := T37_ge s0; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq]
    have := dm_le s0
    by_cases hc : Close s0
    · have := b37_close_le hc; omega
    · have := b37_nclose_le hc
      first
        | omega
        | (rw [dm_lo (by assumption)] at *; omega)
        | (exfalso; exact hc (BitVec.not_lt.mpr (by assumption))))
  all_goals (
    have hN := Nv_eq s0
    have hD := Dv_eq s0
    have h1 := (s0.regs 1).isLt
    have h2 := (s0.regs 2).isLt
    have h3 := (s0.regs 3).isLt
    have h4 := (s0.regs 4).isLt
    first
      | (have := T37_ge s0; omega)
      | (rw [hN, hD]; bv_nat; first | safe omega | grind)
      | (have hd4 : s0.regs 4 = 0#64 := by with_reducible assumption
         have hd3 : ¬ s0.regs 3 = 0#64 := by with_reducible assumption
         have hdl : s0.regs 3 ≤ 4294967295#64 := by with_reducible assumption
         rw [hd4]
         exact mod_small_core _ _ _
           (Nat.pos_of_ne_zero fun h => hd3 (BitVec.eq_of_toNat_eq (by simpa using h)))
           (by have := BitVec.le_def.mp hdl; simp at this; omega))
      | (apply umod_post s0
         first
           | (have hlt : Nv s0 < Dv s0 := by (rw [hN, hD]; bv_nat; first | safe omega | grind)
              rw [Nat.mod_eq_of_lt hlt, hN] <;> (bv_nat; first | safe omega | grind))
           | (have h0 : Dv s0 = 0 := by (rw [hD]; bv_nat; first | safe omega | grind)
              rw [h0, Nat.mod_zero, hN] <;> (bv_nat; first | safe omega | grind))
           | (have hb1 : 1 * Dv s0 ≤ Nv s0 := by (rw [hN, hD]; bv_nat; first | safe omega | grind)
              have hb2 : Nv s0 < 1 * Dv s0 + Dv s0 := by (rw [hN, hD]; bv_nat; first | safe omega | grind)
              rw [Builtins.Div64.mod_eq_of_bounds hb1 hb2, hN, hD] <;> (bv_nat; first | safe omega | grind))
           | (rw [hN, hD] <;> (bv_nat; simp_all))))

theorem specT_pre (s : State) (h : specT.pre s) : spec.pre s := h

/-- `__umodti3` meets `specT`: at most `T37` CUs. The cut points' obligations are
`satisfies`' (`cutVC_of_pre`; `@` keeps the elaborator from unfolding the `CutVC` goals). -/
theorem satisfiesT_local : Satisfies Builtins.Generated.Code.umodti3.prog e₀ specT :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry_T
    ⟨@cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_37,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_67,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_93,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_105,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_134,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_158,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_178,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_183,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_223,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_236,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_270,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_289,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_314,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_329,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_352,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_359,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_374,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_394,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_412,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_438,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_446,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_460,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_476,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_488,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_528,
      @cutVC_of_pre _ _ spec specT _ _ specT_pre rfl rfl @vc_550⟩

/-- `satisfiesT_local`, wherever a program holds the code. -/
theorem satisfiesT_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.umodti3) :
    Satisfies p e specT :=
  satisfiesT_local.at_leaf umodti3_leaf h fun _ _ =>
    ⟨Iff.rfl, fun _ => Iff.rfl, rfl, by with_unfolding_all rfl⟩

/-! ## On magnitudes -/

/-- The remainder's low word, in `Nat`. -/
theorem rem_lo (s : State) :
    ((s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3)).setWidth 64 = 0#64 ↔
      Nv s % Dv s % 2 ^ 64 = 0 := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_umod, Mul64.toNat_append_eq,
      Mul64.toNat_append_eq] at h'
    simpa [Nv, Dv] using h'
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_umod, Mul64.toNat_append_eq,
      Mul64.toNat_append_eq]
    simpa [Nv, Dv] using h

/-- The bound `__modti3`'s proof uses for its call (`Builtins/Modti3.lean`): `251` minus one
for each zero low word among `n`, `d` and the remainder. -/
def Uw (s : State) : Nat :=
  251 - (if s.regs 1 = 0#64 then 1 else 0) - (if s.regs 3 = 0#64 then 1 else 0) -
    (if ((s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3)).setWidth 64 = 0#64 then 1 else 0)

/-- On a magnitude of an `i128` (`n ≤ 2^127`), `T37` is at most `Uw`. -/
theorem T37_le_uw (s : State) (hn : (s.regs 2).toNat ≤ 2 ^ 63)
    (hn' : (s.regs 2).toNat = 2 ^ 63 → s.regs 1 = 0#64) : T37 s ≤ Uw s := by
  unfold T37 Uw
  have hex := ex_le s
  have hcz : cz s ≤ 1 := by unfold cz; omega
  by_cases h3 : s.regs 3 = 0#64
  · rw [la_dlo h3]
    (repeat' split) <;> omega
  · rw [la_mag h3 hn]
    by_cases hlt : (s.regs 2).toNat < 2 ^ 63
    · have hq : (if Q64 s then cz s else 0) = 0 := by
        by_cases hq : Q64 s
        · simp only [hq, ↓reduceIte]
          unfold Q64 at hq
          unfold cz
          rcases hq with h | h
          · have : (s.regs 4).toNat / 2 ^ 30 = 0 := Nat.div_eq_of_lt h
            omega
          · omega
        · simp only [hq, ↓reduceIte]
      rw [hq]
      (repeat' split) <;> first | omega | (exfalso; contradiction)
    · have hn2 : (s.regs 2).toNat = 2 ^ 63 := by omega
      have hl := hn' hn2
      by_cases hr : ((s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3)).setWidth 64 = 0#64
      · have he : ex s = 0 := by
          unfold ex
          exact ite_eq_left_iff.mpr fun h => absurd ⟨hn2, hl, h3, (rem_lo s).mp hr⟩ h
        (repeat' split) <;> first | omega | (exfalso; contradiction)
      · (repeat' split) <;> first | omega | (exfalso; contradiction)

end Builtins.Umodti3
