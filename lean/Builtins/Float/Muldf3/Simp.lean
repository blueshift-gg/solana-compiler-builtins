import Sbpf.VcgenTac
import Builtins.Float.Muldf3.Impl

/-!
# Simprocs for the symbolic execution of `__muldf3` (`mul_exec`)

## `goto` without its fall-through

`wpInsn` of an unconditional `goto` (`ja`, opcode `0x05`) is `(true = true → k target) ∧
(true = false → k (pc + 1))`. `simp` simplifies both conjuncts before it drops the second,
so it executes the fall-through continuation symbolically too, and in code with many
`goto`s (`__muldf3`'s classification and rounding blocks) that work multiplies along each
path (about 35 times the real paths from `e + 95`).

`muldf3ReduceJa` is a pre-simproc (`↓muldf3ReduceJa` in the `simp` set) that rewrites
`wpInsn W s i k` for a closed `ja` instruction `i` to `k { s with pc := target }`
(`wpInsn_ja`) before `simp` looks inside, so the fall-through is never visited.

## Shifts by a register

`alu64` gives a shift by a register as `d <<< (x.toNat % 64)`. `simp` rewrites `x.toNat`
(sums, shifts) into forms that depend on the order it meets the terms in, so the bytecode's
amount and the transcription's would not end up the same term. `muldf3FoldShift`/`R` (pre)
fold every such shift into `shl d x`/`shr d x` (`Builtins/Float/Muldf3/Impl.lean`, the
transcription's own names for them), and `muldf3UnfoldShiftLit`/`R` (post) turn the ones
whose amount became a literal back into `d <<< k`/`d >>> k`.
-/

namespace Builtins.Float.Muldf3

open Lean Meta Sbpf

/-- `wpInsn` of an unconditional jump is its continuation at the target. -/
theorem wpInsn_ja {W : BitVec 64 → Prop} {s : Sbpf.State} {i : Insn} {k : Sbpf.State → Prop}
    (h : i.opc = 0x05) :
    wpInsn W s i k = k { s with pc := ((s.pc : Int) + 1 + i.off.toInt).toNat } := by
  unfold wpInsn
  rw [h]
  exact propext ⟨fun h => h.1 rfl, fun hk => ⟨fun _ => hk, fun hf => Bool.noConfusion hf⟩⟩

unsafe def evalOpcUnsafe (e : Expr) : MetaM UInt8 := evalExpr UInt8 (mkConst ``UInt8) e

@[implemented_by evalOpcUnsafe]
opaque evalOpc (e : Expr) : MetaM UInt8

/-- `wpInsn W s i k` for a closed `ja` instruction `i`: `k` at the jump target
(`wpInsn_ja`, its hypothesis by `decide`). A pre-simproc: use it as `↓muldf3ReduceJa`. -/
simproc_decl muldf3ReduceJa (wpInsn _ _ _ _) := fun e => do
  let_expr wpInsn W s i k ← e | return .continue
  if i.hasFVar || i.hasMVar then return .continue
  let opcE := mkApp (mkConst ``Insn.opc) i
  let opc ← evalOpc opcE
  unless opc = 0x05 do return .continue
  let eqT ← mkEq opcE (toExpr (0x05 : UInt8))
  let dec ← synthInstance (mkApp (mkConst ``Decidable) eqT)
  let h := mkApp3 (mkConst ``of_decide_eq_true) eqT dec
    (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  let pf := mkAppN (mkConst ``wpInsn_ja) #[W, s, i, k, h]
  let some (_, _, rhs) := (← inferType pf).eq? | return .continue
  return .visit { expr := rhs, proof? := some pf }

/-- `d <<< (x.toNat % 64)` (a shift as `alu64` gives it): `shl d x` (definitionally), so
that `simp` does
not rewrite the amount through `toNat` (its normal forms there depend on the order it
meets the terms in, and the transcription's would not match). A pre-simproc:
`↓muldf3FoldShift`. Shifts by a constant come back through `muldf3UnfoldShiftLit`
once `simp` has evaluated the immediate. -/
simproc_decl muldf3FoldShift ((_ : BitVec 64) <<< (_ : Nat)) := fun e => do
  let fold (d amt : Expr) (f : Name) : SimpM Simp.Step := do
    let_expr HMod.hMod _ _ _ _ a m ← amt | return .continue
    let some 64 ← Nat.fromExpr? m | return .continue
    let_expr BitVec.toNat _ x ← a | return .continue
    return .visit { expr := mkApp2 (mkConst f) d x }
  match_expr e with
  | HShiftLeft.hShiftLeft _ _ _ _ d amt => fold d amt ``shl
  | _ => return .continue

/-- `muldf3FoldShift` for `>>>`. -/
simproc_decl muldf3FoldShiftR ((_ : BitVec 64) >>> (_ : Nat)) := fun e => do
  match_expr e with
  | HShiftRight.hShiftRight _ _ _ _ d amt =>
    let_expr HMod.hMod _ _ _ _ a m ← amt | return .continue
    let some 64 ← Nat.fromExpr? m | return .continue
    let_expr BitVec.toNat _ x ← a | return .continue
    return .visit { expr := mkApp2 (mkConst ``shr) d x }
  | _ => return .continue

/-- `shl d c`/`shr d c` for a literal `c`: back to `d <<< k`/`d >>> k` with `k = c % 64`
(definitionally). A post-simproc, the other half of `muldf3FoldShift`: so a shift by a
constant (an immediate, after `simp` evaluates it) stays a plain shift. -/
simproc_decl muldf3UnfoldShiftLit (shl _ _) := fun e => do
  let_expr shl d c ← e | return .continue
  let some ⟨64, v⟩ ← getBitVecValue? c | return .continue
  return .visit { expr := ← mkAppM ``HShiftLeft.hShiftLeft #[d, mkNatLit (v.toNat % 64)] }

/-- `muldf3UnfoldShiftLit` for `shr`. -/
simproc_decl muldf3UnfoldShiftLitR (shr _ _) := fun e => do
  let_expr shr d c ← e | return .continue
  let some ⟨64, v⟩ ← getBitVecValue? c | return .continue
  return .visit { expr := ← mkAppM ``HShiftRight.hShiftRight #[d, mkNatLit (v.toNat % 64)] }

end Builtins.Float.Muldf3
