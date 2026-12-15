import Builtins.Float.Divdf3.Annot
import Builtins.Float.Divdf3.Tight

/-! # `__divdf3`, layer 1: the long division, the rounding and the packing

Obligations of `Divdf3.ann` (`Builtins/Float/Divdf3/Annot.lean`), one theorem each,
assembled in `Builtins/Float/Divdf3/Layer1.lean`: the two-`udiv` long division and its
correction (`e + 168`), the `shift >= 64` return (`e + 203`), the round-half-to-even
increment (`e + 212`), and the overflow return and the packing (`e + 231`).

The path conditions and the transcription's `if` conditions must meet in one syntactic
form. Where `simp` normalizes the two differently (shift amounts read in `Nat`), the
bytecode's form is rewritten into the transcription's (`amt_shift`, `amt_halfway`), and
the transcription is then unfolded only as far as the path conditions are stated.

The variants (`Builtins/Float/Divdf3/Annot.lean`) charge less when both operands are
subnormal, so these obligations run `dv_run_v`: `v_split` evaluates each variant
inequality by cases on `SubA`, `SubB`, and `sub_contra` refutes the paths the smaller
variants do not pay for (a subnormal result at `e + 203` and `e + 231`, an exact tie at
`e + 212`) with the facts of `Builtins/Float/Divdf3/Tight.lean`. -/

open Sbpf Builtins.Udivmod128
set_option linter.unusedSimpArgs false

namespace Builtins.Float.Divdf3

-- Each obligation needs at most 250k heartbeats (Lean 4.36); the cap leaves 4x headroom,
-- so that a toolchain or tactic regression fails fast instead of hanging. One proof at a
-- time (no parallel elaboration), to bound the memory.
set_option maxHeartbeats 1000000
set_option Elab.async false

/-! The facts of `Builtins/Float/Divdf3/Tight.lean`, stated in the syntactic form of the
path conditions (`hA`, `hB` as `v_split` states them; `nOf`, `dOf`, the unfolded
`quotient`), so that `sub_contra` matches them with `with_reducible` (a default-transparency
`assumption` would unfold the `BitVec` terms). -/

theorem slt_expo_s0 {s0 : State} (h : specialCase (s0.regs 1) (s0.regs 2) = none)
    (hA : s0.regs 1 >>> 52 &&& 0x7ff#64 = 0#64) (hB : s0.regs 2 >>> 52 &&& 0x7ff#64 = 0#64) :
    (0#64).slt (expo (s0.regs 1) (s0.regs 2)) = true :=
  slt_expo_of_sub h hA hB

theorem slt_sext_expo_s0 {s0 : State} (h : specialCase (s0.regs 1) (s0.regs 2) = none)
    (hA : s0.regs 1 >>> 52 &&& 0x7ff#64 = 0#64) (hB : s0.regs 2 >>> 52 &&& 0x7ff#64 = 0#64) :
    (0#64).slt ((expo (s0.regs 1) (s0.regs 2) <<< 32).sshiftRight 32) = true :=
  slt_sext_expo_of_sub h hA hB

theorem no_tie_s0 {s0 : State} (h : specialCase (s0.regs 1) (s0.regs 2) = none)
    (hA : s0.regs 1 >>> 52 &&& 0x7ff#64 = 0#64) (hB : s0.regs 2 >>> 52 &&& 0x7ff#64 = 0#64)
    (hr : remainder0 (nOf s0) (dOf s0) =
      if dOf s0 ≤ remainder0 (nOf s0) (dOf s0) then dOf s0 else 0#64)
    (ht : q2 (nOf s0) (dOf s0) + q1 (nOf s0) (dOf s0) <<< 25 + remainderCarry (nOf s0) (dOf s0) &&&
        (0xffffffffffffffff#64 <<<
            ((zext32 (rawShift (expo (s0.regs 1) (s0.regs 2)))).toNat % 64) ^^^
          0xffffffffffffffff#64) =
      1#64 <<< ((zext32 (rawShift (expo (s0.regs 1) (s0.regs 2)) + 0xffffffffffffffff#64)).toNat
        % 64)) : False :=
  no_tie_of_sub h hA hB hr ht

set_option hygiene false in
/-- A path that two subnormal operands cannot take (`hA`, `hB` from `v_split`): a
subnormal result (`slt_expo_of_sub`, `slt_sext_expo_of_sub`) or an exact tie
(`no_tie_of_sub`), all in `Builtins/Float/Divdf3/Tight.lean`. -/
macro "sub_contra" : tactic => `(tactic| (
  guard_target = False
  have hsc : specialCase (s0.regs 1) (s0.regs 2) = none := by with_reducible assumption
  regs_subst_rev
  try simp only [amt_shift, amt_halfway] at *
  first
    | exact no_tie_s0 hsc hA hB (by with_reducible assumption) (by with_reducible assumption)
    | simp only [slt_expo_s0 hsc hA hB, slt_sext_expo_s0 hsc hA hB, Bool.true_eq_false] at *))

/-- `dv_run` with the variants first: `v_split` closes the paths the variant pays
for, `sub_contra` the ones two subnormal operands cannot take, before `dsolve` (which
would otherwise try its closers on the unevaluated variants). -/
syntax "dv_run_v" (" [" Lean.Parser.Tactic.simpArg,* "]")? : tactic

macro_rules
  | `(tactic| dv_run_v $[[$args,*]]?) => `(tactic| (
      vc_goal [divdf3ImplSpec, ann]
      vcgen_exec $[[$args,*]]?
      all_goals vsplit
      all_goals vcgen_destruct
      all_goals vcgen_canon
      all_goals try v_split
      all_goals try sub_contra
      all_goals try dsolve
      all_goals regs_subst_rev
      all_goals try dsolve))

-- cut point e + 168: the long division. The bytecode tests `numerator < denominator` and
-- `remainder >= denominator` twice each, so half of its 16 paths are contradictory. The
-- `udiv`s' zero-divisor aborts are excluded by `dsolve` (`(D >> 21) + 1 ≠ 0`).
theorem vc_168 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 168) := by
  dv_run_v [divdf3ImplSpec, ann, I168, I203, Keep]
  all_goals (
    first
      | (have h : normSig (s0.regs 1) ||| 4503599627370496#64 <
            normSig (s0.regs 2) ||| 4503599627370496#64 := by with_reducible assumption
         simp only [nOf, dOf, numer_of_lt h, expo_of_lt h, q1, q2, r1, remainder0, remainderCarry,
           denom, withImplicit, divisor32, implicitBit, BitVec.reduceShiftLeftShiftLeft] at *)
      | (have h : normSig (s0.regs 2) ||| 4503599627370496#64 ≤
            normSig (s0.regs 1) ||| 4503599627370496#64 := by with_reducible assumption
         simp only [nOf, dOf, numer_of_le h, expo_of_le h, q1, q2, r1, remainder0, remainderCarry,
           denom, withImplicit, divisor32, implicitBit, BitVec.reduceShiftLeftShiftLeft] at *))
  all_goals try rfl
  all_goals try (first | (with_reducible contradiction) | (exfalso; bv_contra))
  all_goals try (split <;> first | rfl | (with_reducible contradiction) | (exfalso; bv_contra))

-- cut point e + 203: `shift = 2` or `3 - exponent`; `shift >= 64` returns the signed zero
theorem vc_203 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 203) := by
  dv_run_v [divdf3ImplSpec, ann, I203, I212, Keep]
  all_goals (
    first
      | (have hp : (0#64).slt (expo (s0.regs 1) (s0.regs 2)) = true := by
           with_reducible assumption
         try simp only [rawShift_of_pos hp, divdf3Impl_of_none (by with_reducible assumption),
           roundPack])
      | (have hp : (0#64).slt (expo (s0.regs 1) (s0.regs 2)) = false := by
           with_reducible assumption
         try simp only [rawShift_of_nonpos hp, divdf3Impl_of_none (by with_reducible assumption),
           roundPack]))
  all_goals try (split <;>
    first | (with_reducible rfl) | (exfalso; with_reducible contradiction) | (exfalso; bv_contra))
  all_goals try (simp only [zext32]; with_reducible assumption)
  all_goals try exact (by decide : zext32 2#64 ≤ 63#64)
  all_goals try (
    refine eq_ite_pos ?_ (by with_reducible rfl)
    simp only [zext32]; with_reducible assumption)

-- cut point e + 212: `significand`, `discarded`, `halfway`, and the rounding increment
theorem vc_212 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 212) := by
  dv_run_v [divdf3ImplSpec, ann, I212, I231, Keep]
  all_goals try simp only [amt_shift, amt_halfway] at *
  all_goals try simp only [roundedSig, shl, lshr, quotient, remainder, ne_eq, sub_eq_zero_iff']
  all_goals (
    first
      | (refine eq_ite_pos ?_ (by with_reducible rfl)
         first
           | exact Or.inl (by with_reducible assumption)
           | exact Or.inr ⟨by with_reducible assumption, Or.inl (by with_reducible assumption)⟩
           | exact Or.inr ⟨by with_reducible assumption, Or.inr (by with_reducible assumption)⟩)
      | (refine eq_ite_neg ?_ (by with_reducible rfl)
         rintro (h | ⟨h1, h2 | h2⟩) <;>
           first | (exfalso; bv_contra) | (with_reducible contradiction)))

-- cut point e + 231: `exponent >= 0x7ff` returns infinity, else pack
theorem vc_231 : CutVC Builtins.Generated.Code.divdf3.prog e₀ divdf3ImplSpec (ann e₀) (e₀ + 231) := by
  dv_run_v [divdf3ImplSpec, ann, I231, Keep]
  all_goals (
    have hn : specialCase (s0.regs 1) (s0.regs 2) = none := by with_reducible assumption
    have h63 : ¬ 63#64 < zext32 (rawShift (expo (s0.regs 1) (s0.regs 2))) :=
      BitVec.not_lt.mpr (by with_reducible assumption)
    rw [divdf3Impl_of_none hn]
    simp only [roundPack, exponentBits, h63, sext32, nOf, dOf, infRep, ite_false]
    simp only [*, ite_true, ite_false, Bool.false_eq_true, BitVec.add_zero])

end Builtins.Float.Divdf3
