import Builtins.Udivti3.General

/-!
# `__udivti3` on magnitudes of `i128` values: at most 241 CUs (proved)

`satisfiesMag`: the bytecode of `__udivti3` meets `specMag`, which is `spec` (same post and
writes) for dividends with `n_hi ≤ 2^63`, the magnitudes `__divti3` passes it, with the bound
241 on the quotient paths (`d_hi ≠ 0`, `d ≤ n`, `QPath`) and 240 on the others, instead of
244. It is the callee summary of `__divti3` (`Builtins/Divti3.lean`), whose costliest sign
fix-up (19 CUs) needs a quotient with a zero low half, so none of the quotient paths (whose
quotients are in `[1, 2^64)`).

The 3 CUs: `__udivti3` reaches 244 only when the first digit loop of its 64-bit quotient
path takes two corrections, and with `n_hi ≤ 2^63` that loop's estimate is at most one above
the digit (`kle1`, `Builtins/Udivmod128/Mag.lean`). The potentials `ml` and `W` of
`Builtins/Udivti3/Annot.lean` charge for that, so every obligation of a cut point is
`satisfies`' own (`cutVC_of_pre`: a cut point's obligation reads the spec's post and writes
only, and the stronger `pre` only narrows its entry states); only the entry obligation is
proved again (`vc_entry_mag`), against the new bound.

241 is tight: `__divti3`'s costliest input (`Builtins/Divti3/Worst.lean`) makes this call on
`n = 2^127` and takes 241 CUs in it.
-/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Udivmod128

/-- `wpStep` reads neither the spec's `pre` nor its bound. -/
theorem wpStep_withPreBound (p : Program) (sp : Spec) (P : State → Prop) (f : State → Nat)
    (a : Annot p) (s0 : State) (B n : Nat) (s : State) (acc : Nat) :
    wpStep p { sp with pre := P, cuBound := f } a s0 B n s acc = wpStep p sp a s0 B n s acc := by
  induction n generalizing s acc with
  | zero => rfl
  | succ n ih =>
    rw [wpStep_succ, wpStep_succ]
    have : wpStep p { sp with pre := P, cuBound := f } a s0 B n = wpStep p sp a s0 B n :=
      funext fun s => funext fun acc => ih s acc
    rw [this]
    rfl

/-- A cut point's obligation holds for a spec with the same post and writes and a stronger
`pre` (it does not read the bound). -/
theorem cutVC_of_pre {p : Program} {e : Nat} {sp sp' : Spec} {a : Annot p} {j : Nat}
    (hpre : ∀ s, sp'.pre s → sp.pre s) (hpost : sp'.post = sp.post) (hw : sp'.writes = sp.writes)
    (h : CutVC p e sp a j) : CutVC p e sp' a j := by
  have hsp : sp' = { sp with pre := sp'.pre, cuBound := sp'.cuBound } := by
    cases sp; cases sp'; simp_all
  intro s0 hpre' hpc s hinv
  rw [hsp, wpStep_withPreBound]
  exact h s0 (hpre _ hpre') hpc s hinv

end Builtins.Udivmod128

namespace Builtins.Udivti3

/-- `1` on the quotient paths (`d_hi ≠ 0`, `d ≤ n`), else `0`. -/
@[irreducible] def qb (s : State) : Nat := if s.regs 4 ≠ 0#64 ∧ Dv s ≤ Nv s then 1 else 0

theorem qb_le (s : State) : qb s ≤ 1 := by unfold qb; split <;> omega

theorem qb_one {s : State} (h4 : ¬ s.regs 4 = 0#64) (h : Dv s ≤ Nv s) : qb s = 1 := by
  unfold qb; simp only [ne_eq, h4, not_false_eq_true, h, and_self, ↓reduceIte]

theorem qb_zero {s : State} (h : ¬ (s.regs 4 ≠ 0#64 ∧ Dv s ≤ Nv s)) : qb s = 0 := by
  unfold qb; simp only [h, ↓reduceIte]

/-- `spec` on dividends with `n_hi ≤ 2^63` (every `i128` magnitude): at most 241 CUs on
the quotient paths, 240 on the others. -/
def specMag : Spec :=
  { spec with
    pre := fun s => DivPre s ∧ (s.regs 2).toNat ≤ 2 ^ 63
    cuBound := fun s => 240 + qb s }

set_option maxHeartbeats 1000000 in
set_option Elab.async false in
/-- The entry obligation against `specMag`: `vc_entry`'s paths, with `ml = 0` (`n_hi ≤ 2^63`)
and `qb = 1` on the path to the quotient paths' first cut point. -/
theorem vc_entry_mag : EntryVC Builtins.Generated.Code.udivti3.prog e₀ specMag (ann e₀) := by
  vc_goal [specMag, spec, ann]
  div_cut_entry [specMag]
  all_goals cu_only (try (simp only [cuv_eq, LCost, RCost] at ⊢; have := qb_le s0; clear_all; omega))
  all_goals cu_only (
    simp only [cuv_eq]
    have := dl_le s0
    have hm : ml s0 = 0 := ml_mag (by assumption)
    by_cases hc : Close s0
    · rw [B35_close hc]; omega
    · rw [B35_nclose hc, hm]
      have hq : qb s0 = 1 := qb_one (by assumption) (by
        have hNv := Nv_eq s0
        have hDv := Dv_eq s0
        have h1 := (s0.regs 1).isLt
        have h2 := (s0.regs 2).isLt
        have h3 := (s0.regs 3).isLt
        have h4 := (s0.regs 4).isLt
        bv_nat; first | omega | grind)
      rw [hq]
      first
        | omega
        | (rw [dl_lo (by assumption)]; omega)
        | (exfalso; exact hc (BitVec.not_lt.mpr (by assumption))))
  all_goals (
    have hNv := Nv_eq s0
    have hDv := Dv_eq s0
    have h1 := (s0.regs 1).isLt
    have h2 := (s0.regs 2).isLt
    have h3 := (s0.regs 3).isLt
    have h4 := (s0.regs 4).isLt
    first
      | (have := qb_le s0; omega)
      | (apply udiv_post0 s0
         first
           | (have hD : Dv s0 = 0 := by bv_nat; omega
              rw [hD, Nat.div_zero])
           | (apply Nat.div_eq_of_lt
              bv_nat
              first | safe omega | grind))
      | (apply udiv_post1 s0
         all_goals bv_nat
         all_goals first | safe omega | grind)
      | (apply udiv_post s0
         have hn : s0.regs 2 = 0#64 := by assumption
         have hd : s0.regs 4 = 0#64 := by assumption
         simp [Nv, Dv, hn, hd])
      | (have hd4 : s0.regs 4 = 0#64 := by assumption
         have hd3 : ¬ s0.regs 3 = 0#64 := by assumption
         have hdl : s0.regs 3 ≤ 4294967295#64 := by assumption
         rw [hd4]
         exact div_small_core _ _ _
           (Nat.pos_of_ne_zero fun h => hd3 (BitVec.eq_of_toNat_eq (by simpa using h)))
           (by have := BitVec.le_def.mp hdl; simp at this; omega))
      | (bv_nat; first | safe omega | grind))

/-- Off the quotient paths, or with a quotient whose low word is 0 (which the quotient
paths never return: their quotients are in `[1, 2^64)`), `specMag`'s bound is 240. The form
`__divti3`'s callee summary uses (`Builtins/Divti3.lean`). -/
theorem qb_le_lo (s : State) :
    240 + qb s ≤
      if ((s.regs 2 ++ s.regs 1) / (s.regs 4 ++ s.regs 3)).setWidth 64 = 0#64 then 240 else 241 := by
  by_cases hq : s.regs 4 ≠ 0#64 ∧ Dv s ≤ Nv s
  · have h4 : ¬ s.regs 4 = 0#64 := hq.1
    rw [qb_one h4 hq.2]
    split
    case isFalse => omega
    rename_i h
    exfalso
    have h' := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_udiv, Mul64.toNat_append_eq,
      Mul64.toNat_append_eq] at h'
    rw [← Nv_eq, ← Dv_eq] at h'
    have hD := Dv_ge64 h4
    have hN := Nv_lt s
    have h1 : 1 ≤ Nv s / Dv s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2 : Nv s / Dv s < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      have : 2 ^ 64 * 18446744073709551616 ≤ 2 ^ 64 * Dv s := Nat.mul_le_mul_left _ hD
      omega)
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h'
    omega
  · rw [qb_zero hq]; split <;> omega

/-- `specMag`'s `pre` is `spec`'s and more. -/
theorem specMag_pre (s : State) (h : specMag.pre s) : spec.pre s := h.1

/-- `__udivti3` meets `specMag`: at most 241 CUs on dividends with `n_hi ≤ 2^63` (240 off the
quotient paths). The cut points' obligations are `satisfies`' (`cutVC_of_pre`; `@` keeps the
elaborator from unfolding the `CutVC` goals). -/
theorem satisfiesMag_local : Satisfies Builtins.Generated.Code.udivti3.prog e₀ specMag :=
  vcgen_sound_split (by simp only [Sbpf.CutsAnnotated, ann]; decide) @vc_entry_mag
    ⟨@cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_35,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_65,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_89,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_101,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_130,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_154,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_173,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_178,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_220,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_231,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_283,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_302,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_332,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_346,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_367,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_374,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_389,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_406,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_424,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_450,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_458,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_473,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_486,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_499,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_544,
      @cutVC_of_pre _ _ spec specMag _ _ specMag_pre rfl rfl @vc_555⟩

/-- `satisfiesMag_local`, wherever a program holds the code. -/
theorem satisfiesMag_at (p : Program) (e : Nat) (h : Contains p e Builtins.Generated.Code.udivti3) :
    Satisfies p e specMag :=
  satisfiesMag_local.at_leaf udivti3_leaf h fun _ _ =>
    ⟨Iff.rfl, fun _ => Iff.rfl, rfl, by with_unfolding_all rfl⟩

end Builtins.Udivti3
