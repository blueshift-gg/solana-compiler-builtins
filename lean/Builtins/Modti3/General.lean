import Builtins.Modti3.Spec
import Builtins.Modti3.Local
import Builtins.Modti3.Worst
import Builtins.Divti3.Lemmas
import Builtins.Umodti3.Mag
import Builtins.Float.Entry
import Builtins.Witness
import Builtins.Correct
import Sbpf.VcgenTac

/-!
# `__modti3`: i128 remainder (proved, for any program that holds its code)

ABI (the harness wrapper's call site, as for `__umodti3`): `a = r2:r1` (hi:lo), `b = r4:r3`,
the remainder in `r2:r0`.

`__modti3` takes the magnitudes of `a` and `b` (negating each negative one on its halves:
`lo' = -lo`, `hi' = -hi` or `-1 - hi` by whether `lo = 0`), calls the proved `__umodti3` on them,
and negates the remainder the same way when `a` is negative. It is 23 instructions and one
nested `call` (slot 14), so it writes no memory of its own; its `pre` gives what the call needs
(`Builtins/Modti3/Spec.lean`).

Proof: `impl_local` runs the 27 paths with `vcgen_tac`'s symbolic execution, on the local
program `modti3Q` (`Builtins/Modti3/Local.lean`: the code, then `__umodti3`'s), the nested call
summarized by `__umodti3`'s proved spec with its CU potentials' bound (`Umodti3.satisfiesT_at`,
`Builtins/Umodti3/Mag.lean`, at the callee's slot of `modti3Q`), on `i128` magnitudes (`n ≤ 2^127`), its post flipped
(`umodSpec`, so that `simp` rewrites the remainder into the returned registers): `r2:r0 =
a.srem b`, core's signed remainder (`BitVec.srem`: the magnitudes' remainder, negated when
`a` is negative). The lemmas are `__divti3`'s (`Builtins/Divti3/Lemmas.lean`). Then core's
`BitVec.toInt_srem` gives the spec's post, `Int.tmod`, exactly. `impl_at` moves the run to any
program that holds the code at `e` and `__umodti3`'s at `e'`, the call at `e + 14` reaching
`e'` (`Satisfies.reloc`); `Builtins/Modti3.lean` states every theorem for the harness at its
entry.

**CU bound** (271, tight): the wrapper's path plus `__umodti3`'s bound on the magnitudes. The
wrapper's paths cost at most 20 plus one for each zero low word among the magnitudes `n`,
`d` and the remainder (each negation costs one more on a zero low word; all three negations
run when `a` and `b` are negative). `__umodti3` costs at most 253, and on magnitudes at most
251 minus one for each of them (`Umodti3.Uw`, `T37_le_uw`): 250 (its first digit loop takes
at most one correction), 249 when `n < 2^127` (`clz(d_hi) = 33` then never takes the 64-bit
quotient path), 239 when `d_lo = 0` (no correction in that loop), and 245 for `n = 2^127`
with a remainder whose low word is 0 (no costliest final correction). So every path costs
at most 271.

271 is reached: `a = i128::MIN` over `b = -0x40242031_ec2ca713651d06ec` costs 271
(`Builtins/Modti3/Worst.lean`: `__umodti3` 250, the wrapper 21), and `modti3_not_cu270_at`
refutes every bound below it.

No vacuity: `modti3_not_wrong_post_at` refutes the post with the remainder plus one (on
`-7 % 2 = -1`).
-/

open Sbpf Builtins.Divti3

namespace Builtins.Modti3

/-- `__umodti3`'s proved spec with its post flipped (`remainder = r2:r0`), so that `simp`
rewrites the remainder into the returned registers. -/
def umodSpec : Spec :=
  { Umodti3.specT with
    pre := fun s => Udivmod128.DivPre s ∧ (s.regs 2).toNat ≤ 2 ^ 63 ∧
      ((s.regs 2).toNat = 2 ^ 63 → s.regs 1 = 0#64)
    post := fun s s' => (s.regs 2 ++ s.regs 1) % (s.regs 4 ++ s.regs 3) = s'.regs 2 ++ s'.regs 0
    cuBound := Umodti3.Uw }

/-- `umodSpec` at the callee's slot of the local program. -/
theorem umod_sat : Satisfies modti3Q Generated.Code.modti3.len umodSpec :=
  (Umodti3.satisfiesT_at _ _ modti3Q_umodti3).mono (fun _ h => h.1) (fun _ _ _ h => h.symm) (fun _ _ _ h => h)
    (fun s h => Umodti3.T37_le_uw s h.2.1 h.2.2)

/-- The nested call (slot `14`) summarized by `__umodti3`'s spec, which the local program holds
after `__modti3` (slot 23). -/
def annot : Annot modti3Q where
  calls j := if j = 14 then some ⟨Generated.Code.modti3.len, umodSpec, umod_sat⟩ else none

/-- The bytecode spec: `r2:r0 = a.srem b`. -/
def implSpec : Spec := { spec with post := fun s s' => s'.regs 2 ++ s'.regs 0 = (A s).srem (B s) }

set_option maxHeartbeats 1000000 in
/-- `__modti3` returns `a.srem b` within 271 CUs (the local program). -/
theorem impl_local : Satisfies modti3Q 0 implSpec := by
  vcgen_unfold (a := annot) [implSpec, spec, annot, Generated.Code.modti3, umodSpec, Umodti3.specT,
    Umodti3.spec, Umodti3.Uw, A, B, FrameOk, Udivmod128.DivPre]
  vcgen_split
  vcgen_destruct
  all_goals (try simp only [nonneg_iff, nonneg_false] at *)
  all_goals vcgen_destruct
  all_goals first
    | omega
    | (exfalso; apply lo_zero_contra <;> with_reducible assumption)
    | (exfalso; apply lo_nonzero_contra <;> with_reducible assumption)
    | exact ⟨_, rfl⟩
    | exact ⟨_, ‹_ = v3Regions _›⟩
    | (simp_all [BitVec.srem_eq, msb_append, neg_append]; done)
    | bv_omega
    | (simp only [BitVec.msb_eq_decide, decide_eq_true_eq, decide_eq_false_iff_not] at *; bv_omega)

/-- `__modti3` returns `a.srem b` within 271 CUs, in any program that holds its code at `e`
and `__umodti3`'s at `e'`, the call at `e + 14` reaching `e'`. -/
theorem impl_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.umodti3) :
    Satisfies p e implSpec :=
  Satisfies.reloc (x := (⟨0, Generated.Code.modti3.len⟩, e)) (modti3_link h hc ha)
    (by simp [calleePieces]) (by pc_free) impl_local

/-- Every call entry with a free call level meets the `pre`. -/
theorem pre_of_callEntry {p : Program} {s : State} (h : CallEntry p s)
    (hd : s.frames.length + 1 < maxCallDepth) : spec.pre s := by
  refine ⟨hd, ?_, callEntry_frameOk h⟩
  obtain ⟨-, -, hr10, -⟩ := h
  have hm : mmStackStart.toNat = 0x200000000 := rfl
  rw [hr10, BitVec.toNat_add, hm, BitVec.toNat_ofNat]
  simp only [stackFrameSize, stackEnd, maxCallDepth] at hd ⊢
  omega

end Builtins.Modti3

namespace Builtins

open Builtins.Modti3

/-- The semantics of `__modti3`, the same for every build: `Modti3.spec` without its bound
(`Builtins/Correct.lean`). -/
def modti3Sem : SemSpec := Modti3.spec.sem

/-- `__modti3` meets its spec, non-vacuously, in any program that holds its code at `e` and
`__umodti3`'s at `e'`, the call at `e + 14` reaching `e'`. -/
theorem modti3_verified_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.umodti3) :
    Verified p e (modti3Sem.withBound Modti3.spec.cuBound) :=
  show Verified p e Modti3.spec from {
  sat := (impl_at p e e' h hc ha).mono (fun _ h => h)
    (fun s s' _ h => by
      show (s'.regs 2 ++ s'.regs 0).toInt = (A s).toInt.tmod (B s).toInt
      rw [h, BitVec.toInt_srem])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := Float.feasible_of_entryState (cu := 271)
    (pre_of_callEntry (Float.entryState_callEntry p _ _) (by decide_pc)) (Nat.le_refl _)
  cuIndep := fun _ _ => rfl }

/-- Every build of `__modti3` must meet `modti3Sem`: this one does (within the harness bound). -/
theorem modti3_correct_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.umodti3) :
    Correct p e modti3Sem :=
  (modti3_verified_at p e e' h hc ha).correct

/-! ## No vacuity -/

/-- `-7 % 2` (`a = r2:r1 = -7`, `b = r4:r3 = 2`) at slot `e`: the remainder is `-1`. -/
def modti3WitnessAt (e : Nat) : State :=
  argState e 271 0xfffffffffffffff9#64 0xffffffffffffffff#64 2#64 0#64

/-- The remainder plus one. -/
def modti3PostPlusOne (s s' : State) : Prop :=
  (s'.regs 2 ++ s'.regs 0).toInt = (A s).toInt.tmod (B s).toInt + 1

theorem modti3_not_wrong_post_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.umodti3) :
    ¬ Correct p e { modti3Sem with post := modti3PostPlusOne } :=
  have hp : Modti3.spec.pre (modti3WitnessAt e) :=
    pre_of_callEntry (argState_callEntry p _ _ _ _ _ _) (by decide_pc)
  Correct.refute_post (sp := Modti3.spec) (modti3_verified_at p e e' h hc ha).sat
    (modti3_verified_at p e e' h hc ha).cuIndep (modti3WitnessAt e)
    (fun _ => hp) (fun _ => hp) rfl (argState_frames _ _ _ _ _ _) fun _ s' h h' => by
      simp only [Modti3.spec, modti3PostPlusOne] at h h'
      rw [h] at h'
      omega

/-- The bound is tight: the costliest input (`Builtins/Modti3/Worst.lean`) runs out of 270
CUs, so no bound below 271 holds. -/
theorem modti3_not_cu270_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.umodti3) :
    ¬ Satisfies p e { Modti3.spec with cuBound := fun _ => 270 } :=
  Satisfies.refute_fault (Modti3.Worst.witnessAt e 270)
    (pre_of_callEntry (argState_callEntry p _ _ _ _ _ _) (by decide_pc)) rfl
    (argState_frames _ _ _ _ _ _) (Nat.le_refl _) (Modti3.Worst.faults_at p e e' h hc ha)

/-- No bound below 270 holds either (`modti3_not_cu270_at`; the costliest input found before
the bound was tight cost 270). -/
theorem modti3_not_cu269_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.modti3)
    (hc : CallsTo p (e + 14) e') (ha : Contains p e' Generated.Code.umodti3) :
    ¬ Satisfies p e { Modti3.spec with cuBound := fun _ => 269 } := fun h' =>
  modti3_not_cu270_at p e e' h hc ha (h'.mono (fun _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
    (fun _ _ => Nat.le_succ 269))

end Builtins
