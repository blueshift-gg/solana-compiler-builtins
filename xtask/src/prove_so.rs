//! `xtask prove-so`: prove a program's own copies of the libcalls.
//!
//! `verify-so` accepts a libcall copy only when it is the proved harness body,
//! byte for byte. A program built with other flags (opt-level, overflow checks,
//! LTO mode) compiles the libcalls differently: the corpus of
//! CONTRIBUTING.md ("Verifying a program's libcalls") shows that at
//! `opt-level = 3` with fat LTO, as in the harness, `memset`, `memmove` and
//! `memcmp` already differ, and at other levels almost every libcall does.
//! Each such copy must still meet its libcall's semantics, `<name>Sem`
//! (`Builtins/Correct.lean`). This task states that as a Lean theorem,
//! `Correct <program> <slot> <name>Sem`, writes its proof, and runs Lake on it:
//!
//! 1. find the copies: with the program's listing (`--asm`), every function
//!    it names as a libcall that is not the proved body
//!    ([`verify_so::check_named`], exact); without it, the functions
//!    `verify-so` reports as a different copy of a libcall
//!    ([`verify_so::check`]), plus every function whose body calls a memory
//!    syscall (`sol_memset_` for `memset`, ...), which finds the small memory
//!    libcalls the similarity heuristic misses (best effort);
//! 2. write the program as `lean/ProveSo/<Name>/Program.lean` (as
//!    `verify-so --lean` does);
//! 3. for each copy, classify its body ([`Shape`]): loop-free and without
//!    internal calls is the supported class today. Its CU bound is computed
//!    from the CFG ([`Shape::bound`]: the longest path, plus `memOpCost n` per
//!    syscall on it), and its proof is the canonical proof script of the
//!    libcall ([`template`]) re-run on the copy at that bound;
//! 4. build each proof module with Lake, one at a time, and report it proved
//!    (`#print axioms` showing only the allowed axioms) or failed, with the
//!    first error (the goal Lean could not close).
//!
//! Copies with a loop (`memcmp`, `__udivti3`), with internal calls (the
//! `opt-level = "z"` floats call outlined helpers), or of the large floats
//! (`__adddf3`, `__muldf3`, `__divdf3`, whose proofs cut at join nodes with
//! invariants tied to the harness's registers) are reported as unsupported,
//! with the reason.
//!
//! The generated files are not committed (`lean/ProveSo` is in .gitignore) and
//! not a default Lake target (lean/lakefile.toml).

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
    process::Command,
};

use sbpf_lean_conformance::{elf, generate};

use crate::{
    extract::{self, body},
    verify_so::{self, Status},
};

/// The axioms a generated proof may use (as `scripts/lean-check.sh`).
const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

fn slot(text: &[u8], pc: u64) -> [u8; 8] {
    text.get(8 * pc as usize..8 * pc as usize + 8)
        .map(|s| s.try_into().unwrap())
        .unwrap_or([0; 8])
}

fn off(i: [u8; 8]) -> i16 {
    i16::from_le_bytes([i[2], i[3]])
}

fn imm(i: [u8; 8]) -> i32 {
    i32::from_le_bytes(i[4..8].try_into().unwrap())
}

fn is_syscall(i: [u8; 8]) -> bool {
    i[0] == 0x85 && i[1] >> 4 == 0
}

fn is_internal_call(i: [u8; 8]) -> bool {
    (i[0] == 0x85 && i[1] >> 4 == 1) || i[0] == 0x8d
}

/// The successors of the instruction at `pc` within its function (calls fall
/// through), as in [`extract::body`].
fn succs(text: &[u8], pc: u64) -> Vec<u64> {
    let i = slot(text, pc);
    let jump = (pc as i64 + 1 + off(i) as i64) as u64;
    match (i[0], i[0] & 7) {
        (0x95, _) => vec![],
        (0x18, _) => vec![pc + 2],
        (0x05, _) => vec![jump],
        (0x85 | 0x8d, _) => vec![pc + 1],
        (_, 5 | 6) => vec![jump, pc + 1],
        _ => vec![pc + 1],
    }
}

/// The control-flow facts of a body that decide how it can be proved.
#[derive(Debug, PartialEq)]
pub struct Shape {
    /// Slots in the body (an `lddw` counts two).
    pub slots: usize,
    /// Whether some jump closes a cycle.
    pub has_loop: bool,
    /// Whether it calls a function of the program (`call` to a slot, `callx`).
    pub calls: bool,
    /// The most instructions on a path from the entry with the back edges (of a
    /// depth-first search) removed: on a loop-free body, the most any run
    /// executes (one CU each, the `exit` and an `lddw` included).
    pub longest: u64,
    /// The most instructions around one cycle (a back edge's head to its tail
    /// and back); 0 without loops.
    pub cycle: u64,
    /// Loop-free only: the most syscalls on any path.
    pub syscalls: u64,
    /// The syscall instructions in the body.
    pub syscall_sites: u64,
    /// Whether a syscall lies on a cycle.
    pub syscall_in_cycle: bool,
}

impl Shape {
    pub fn of(text: &[u8], entry: u64) -> Option<Shape> {
        let b = body(text, entry)?;
        let calls = b.iter().any(|&pc| is_internal_call(slot(text, pc)));
        let back = back_edges(text, entry);
        let (longest, syscalls) = longest_from(text, entry, &back, &mut BTreeMap::new());
        let cycle = back
            .iter()
            .filter_map(|&(u, h)| longest_to(text, h, u, &back, &mut BTreeMap::new()))
            .max()
            .unwrap_or(0);
        let sys: Vec<u64> = b
            .iter()
            .copied()
            .filter(|&pc| is_syscall(slot(text, pc)))
            .collect();
        let syscall_in_cycle = sys.iter().any(|&pc| on_cycle(text, pc));
        Some(Shape {
            slots: b.len(),
            has_loop: !back.is_empty(),
            calls,
            longest,
            cycle,
            syscalls,
            syscall_sites: sys.len() as u64,
            syscall_in_cycle,
        })
    }

    /// How to prove a copy of this shape, in the order to try: the canonical
    /// script as it is on a loop-free body; on a body with loops but no
    /// syscall in a loop (and a memory libcall, whose inline loops run at most
    /// twice), the loops unrolled by symbolic execution within `fuel`
    /// instructions per path ([`Strategy::Unroll`]), for one to three more
    /// trips around the longest cycle. Too little fuel cuts a feasible path
    /// (the proof fails), too much unrolls infeasible ones far (it times out),
    /// so each is tried in turn.
    pub fn strategies(&self, mem: bool) -> Result<Vec<Strategy>, String> {
        if self.calls {
            return Err("calls a function of the program (needs a call summary)".into());
        }
        if !self.has_loop {
            return Ok(vec![Strategy::LoopFree]);
        }
        if !mem || self.syscall_in_cycle {
            return Err("has a loop (needs invariants at its loop headers)".into());
        }
        Ok((1..=3)
            .map(|k| Strategy::Unroll {
                fuel: self.longest + k * self.cycle,
            })
            .collect())
    }

    /// The CU bound of a copy proved by `st`, as a Lean `State → Nat`: the
    /// longest path (unrolled: the fuel, since a path that returns within
    /// `fuel` instructions executes at most that many), plus `memOpCost n` per
    /// syscall on a path for a memory libcall (`n = r3`, the length; each
    /// syscall of a faithful compilation copies, sets or compares at most `n`
    /// bytes, which the proof checks; unrolled, every syscall site at most
    /// once, as none is on a cycle).
    pub fn bound(&self, mem: bool, st: &Strategy) -> String {
        let (len, sys) = match st {
            Strategy::LoopFree => (self.longest, self.syscalls),
            Strategy::Unroll { fuel } => (*fuel, self.syscall_sites),
        };
        if mem && sys > 0 {
            format!("fun s => {len} + {sys} * memOpCost (s.regs 3).toNat")
        } else {
            format!("fun _ => {len}")
        }
    }
}

/// How a copy is proved (see [`Shape::strategies`]).
#[derive(Clone, Debug, PartialEq)]
pub enum Strategy {
    /// Symbolic execution of every path, no cut points.
    LoopFree,
    /// No cut points either: the loops are unrolled, every path is cut off
    /// after `fuel` instructions (its obligation is then `False`, which the
    /// path's own branch conditions must refute), so only loops that the
    /// inputs bound (the inline paths of the memory builtins, `n <= 2`) pass.
    Unroll { fuel: u64 },
}

impl Strategy {
    /// The annotation `mem_vcgen` runs with.
    fn annot(&self) -> String {
        match self {
            Strategy::LoopFree => "{}".into(),
            Strategy::Unroll { fuel } => format!("{{ fuel := {fuel} }}"),
        }
    }
}

/// Whether the slot `pc` is on a cycle of its function's CFG.
fn on_cycle(text: &[u8], pc: u64) -> bool {
    let mut seen = BTreeSet::new();
    let mut todo = succs(text, pc);
    while let Some(n) = todo.pop() {
        if n == pc {
            return true;
        }
        if seen.insert(n) && n < (text.len() / 8) as u64 {
            todo.extend(succs(text, n));
        }
    }
    false
}

/// The back edges `(from, to)` of a depth-first search from `entry`: removing
/// them leaves the CFG acyclic.
fn back_edges(text: &[u8], entry: u64) -> BTreeSet<(u64, u64)> {
    // Iterative DFS with colours: 1 on the stack, 2 done.
    let mut out = BTreeSet::new();
    let mut colour: BTreeMap<u64, u8> = BTreeMap::new();
    let mut stack: Vec<(u64, usize)> = vec![(entry, 0)];
    colour.insert(entry, 1);
    while let Some(&mut (pc, ref mut k)) = stack.last_mut() {
        let s = succs(text, pc);
        if *k < s.len() {
            let n = s[*k];
            *k += 1;
            match colour.get(&n) {
                Some(1) => {
                    out.insert((pc, n));
                }
                Some(_) => {}
                None => {
                    colour.insert(n, 1);
                    stack.push((n, 0));
                }
            }
        } else {
            colour.insert(pc, 2);
            stack.pop();
        }
    }
    out
}

/// The successors of `pc` without the back edges.
fn dag_succs(text: &[u8], pc: u64, back: &BTreeSet<(u64, u64)>) -> Vec<u64> {
    succs(text, pc)
        .into_iter()
        .filter(|&n| !back.contains(&(pc, n)))
        .collect()
}

/// (instructions, syscalls) of the costliest path from `pc` to its end, the
/// back edges removed; the two maxima separately (each bounds every path, so
/// their combination in the bound does too).
fn longest_from(
    text: &[u8],
    pc: u64,
    back: &BTreeSet<(u64, u64)>,
    memo: &mut BTreeMap<u64, (u64, u64)>,
) -> (u64, u64) {
    if let Some(&r) = memo.get(&pc) {
        return r;
    }
    let tails: Vec<(u64, u64)> = dag_succs(text, pc, back)
        .into_iter()
        .map(|n| longest_from(text, n, back, memo))
        .collect();
    let len = tails.iter().map(|t| t.0).max().unwrap_or(0);
    let sys = tails.iter().map(|t| t.1).max().unwrap_or(0);
    let r = (1 + len, is_syscall(slot(text, pc)) as u64 + sys);
    memo.insert(pc, r);
    r
}

/// The most instructions on a path from `pc` to `to` (both counted), the back
/// edges removed; `None` if there is none.
fn longest_to(
    text: &[u8],
    pc: u64,
    to: u64,
    back: &BTreeSet<(u64, u64)>,
    memo: &mut BTreeMap<u64, Option<u64>>,
) -> Option<u64> {
    if pc == to {
        return Some(1);
    }
    if let Some(&r) = memo.get(&pc) {
        return r;
    }
    let r = dag_succs(text, pc, back)
        .into_iter()
        .filter_map(|n| longest_to(text, n, to, back, memo))
        .max()
        .map(|l| l + 1);
    memo.insert(pc, r);
    r
}

/// The memory syscall a memory libcall calls, and the libcalls it marks.
fn syscall_libcalls(hash: u32) -> &'static [&'static str] {
    match hash {
        h if h == generate::SYS_MEMCPY => &["memcpy"],
        h if h == generate::SYS_MEMMOVE => &["memmove"],
        h if h == generate::SYS_MEMSET => &["memset"],
        h if h == generate::SYS_MEMCMP => &["memcmp", "bcmp"],
        _ => &[],
    }
}

/// A libcall copy to prove: (registry name, slot).
pub type Copy = (String, u64);

/// The copies of `prog` that are not the proved bodies (module doc, step 1).
pub fn copies(p: &verify_so::Proved, prog: &[u8], vaddr: u64, entry: u64) -> Vec<Copy> {
    let r = verify_so::check(p, prog, vaddr, entry);
    let mut out: BTreeSet<Copy> = BTreeSet::new();
    let mut proved: BTreeSet<Copy> = BTreeSet::new();
    for (n, st) in &r.rows {
        match st {
            Status::Different(d, f) => {
                out.extend(d.iter().map(|(s, _)| (n.clone(), *s)));
                proved.extend(f.iter().map(|s| (n.clone(), *s)));
            }
            Status::Proved(f) => proved.extend(f.iter().map(|s| (n.clone(), *s))),
            Status::Absent => {}
        }
    }
    let proved_slots: BTreeSet<u64> = proved.iter().map(|c| c.1).collect();
    for s in verify_so::function_starts(prog, vaddr, entry) {
        if proved_slots.contains(&s) {
            continue;
        }
        for pc in body(prog, s).unwrap_or_default() {
            let i = slot(prog, pc);
            if is_syscall(i) {
                for n in syscall_libcalls(imm(i) as u32) {
                    out.insert((n.to_string(), s));
                }
            }
        }
    }
    out.into_iter().filter(|c| !proved.contains(c)).collect()
}

/// The copies of `prog` that are not the proved bodies, by name (`--asm`):
/// every function the listing names as a libcall ([`verify_so::check_named`])
/// that is not the proved body, with the helpers it calls.
pub fn copies_named(
    p: &verify_so::Proved,
    prog: &[u8],
    l: &crate::listing::Listing,
    lay: &crate::listing::Layout,
) -> Vec<(Copy, Vec<String>)> {
    let r = verify_so::check_named(p, prog, l, lay);
    let mut out = Vec::new();
    for (n, st) in r.rows {
        if let verify_so::Named::Different(cs) = st {
            for c in cs.into_iter().filter(|c| c.diff.is_some()) {
                out.push(((n.clone(), c.at), c.helpers));
            }
        }
    }
    out
}

/// The Lean module name of a copy's proof: `Memset5452`.
pub fn module_name(name: &str, at: u64) -> String {
    let mut c = name.chars();
    let first = c.next().map(|f| f.to_ascii_uppercase()).unwrap_or('X');
    format!("{first}{}{at}", c.as_str())
}

/// A Lean namespace component from a file stem: `libcorpus_heavy` → `LibcorpusHeavy`.
pub fn lean_name(stem: &str) -> String {
    let mut out = String::new();
    for part in stem.split(|c: char| !c.is_ascii_alphanumeric()) {
        let mut c = part.chars();
        if let Some(f) = c.next() {
            out.push(f.to_ascii_uppercase());
            out.push_str(c.as_str());
        }
    }
    if out.chars().next().is_none_or(|c| c.is_ascii_digit()) {
        out.insert(0, 'P');
    }
    out
}

/// The canonical proof script of each libcall, with `{bound}` (a `State →
/// Nat`) to fill in: (imports, opens, the proof of `Verified program entry
/// (<sem>.withBound bound)` as `verified`), for the libcalls whose loop-free
/// copies it handles. Each is the harness proof (`lean/Builtins/...`) with the
/// program, entry and bound replaced.
fn template(name: &str) -> Option<(&'static str, &'static str, &'static str)> {
    // Feasibility at a large meter: every bound here is far below 1000 CUs.
    const MEM_OPEN: &str = "Sbpf Builtins.Mem";
    Some(match name {
        "memset" => (
            "Builtins.Mem.Memset",
            MEM_OPEN,
            r#"theorem verified : Verified program entry (memsetSem.withBound bound) :=
  show Verified _ _ { memsetSpec with cuBound := bound } from
  ⟨by mem_vcgen (a := ANNOT) [memsetSpec, bound, entry, memOpCost, memOpBaseCost, cpiBytesPerUnit,
      V3, Writable, Filled, writeLE, fillMem],
   feasible_of_memEntry (cu := 1000) (r1 := 0x300000000) (r2 := 0x2a) (r3 := 2) (r4 := 0)
     (by mem_feasible [memsetSpec, V3]) (by mem_feasible [bound]),
   fun _ _ => rfl⟩

theorem correct : Correct program entry memsetSem := verified.correct"#,
        ),
        "memmove" => (
            "Builtins.Mem.Memmove",
            MEM_OPEN,
            r#"theorem verified : Verified program entry (memmoveSem.withBound bound) :=
  show Verified _ _ { memmoveSpec with cuBound := bound } from
  ⟨by mem_vcgen (a := ANNOT) [memmoveSpec, bound, entry, memOpCost, memOpBaseCost, cpiBytesPerUnit, V3, Writable,
      Readable, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left'],
   feasible_of_memEntry (cu := 1000) (r1 := 0x300000001) (r2 := 0x300000000) (r3 := 2) (r4 := 0)
     (by mem_feasible [memmoveSpec, V3]) (by mem_feasible [bound]),
   fun _ _ => rfl⟩

theorem correct : Correct program entry memmoveSem := verified.correct"#,
        ),
        "memcpy" => (
            "Builtins.Mem.Memcpy",
            MEM_OPEN,
            r#"theorem verified : Verified program entry (memcpySem.withBound bound) :=
  show Verified _ _ { memcpySpec with cuBound := bound } from
  ⟨by mem_vcgen (a := ANNOT) [memcpySpec, bound, entry, memOpCost, memOpBaseCost, cpiBytesPerUnit, V3, Writable,
      Readable, Disjoint, Copied, writeLE, copyMem, readLE_one, add_sub_cancel_left'],
   feasible_of_memEntry (cu := 1000) (r1 := 0x300000000) (r2 := 0x300000010) (r3 := 2) (r4 := 0)
     (by mem_feasible [memcpySpec, V3, Disjoint]) (by mem_feasible [bound]),
   fun _ _ => rfl⟩

theorem correct : Correct program entry memcpySem := verified.correct"#,
        ),
        "floatundidf" => (
            "Builtins.Float.Floatundidf",
            "Sbpf Builtins.Float Ieee754.Binary64",
            r#"def implSpec : Spec := { floatundidfImplSpec with cuBound := bound }

theorem impl : Satisfies program entry implSpec := by
  vcgen_tac [implSpec, floatundidfImplSpec, floatundidfSpec, bound, entry, undidfCore, clzSmear,
    clzPopc]

theorem verified : Verified program entry (floatundidfSem.withBound bound) :=
  show Verified _ _ { floatundidfSpec with cuBound := bound } from {
  sat := impl.mono (fun _ h => h)
    (fun s s' _ ⟨h0, h1⟩ => by
      show s'.regs 0 = ofNat64 (s.regs 1)
      by_cases hx : s.regs 1 = 0
      · rw [h0 hx, hx]; decide
      · rw [h1 hx, undidfCore_eq _ hx])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry program _ _)) (by decide)
  cuIndep := fun _ _ => rfl }

theorem correct : Correct program entry floatundidfSem := verified.correct"#,
        ),
        "fixunsdfdi" => (
            "Builtins.Float.Fixunsdfdi",
            "Sbpf Builtins.Float Ieee754.Binary64",
            r#"def implSpec : Spec := { fixunsdfdiImplSpec with cuBound := bound }

theorem impl : Satisfies program entry implSpec := by
  vcgen_tac [implSpec, fixunsdfdiImplSpec, fixunsdfdiSpec, bound, entry, fixImpl]

theorem verified : Verified program entry (fixunsdfdiSem.withBound bound) :=
  show Verified _ _ { fixunsdfdiSpec with cuBound := bound } from {
  sat := impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [implSpec, fixunsdfdiImplSpec, fixunsdfdiSpec] at h ⊢; rw [h, fixImpl_eq])
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry program _ _)) (by decide)
  cuIndep := fun _ _ => rfl }

theorem correct : Correct program entry fixunsdfdiSem := verified.correct"#,
        ),
        "gedf2" | "gtdf2" => {
            if name == "gedf2" {
                (
                    "Builtins.Float.Gedf2",
                    "Sbpf Builtins.Float Ieee754.Binary64",
                    GEDF2,
                )
            } else {
                (
                    "Builtins.Float.Gtdf2",
                    "Sbpf Builtins.Float Ieee754.Binary64",
                    GTDF2,
                )
            }
        }
        "negdf2" => (
            "Builtins.Float.Negdf2",
            "Sbpf Builtins.Float",
            r#"theorem verified : Verified program entry (negdf2Sem.withBound bound) :=
  show Verified _ _ { negdf2Spec with cuBound := bound } from
  ⟨by vcgen_tac [negdf2Spec, bound, entry],
   feasible_of_entryState (cu := 1000) (callEntry_frameOk (entryState_callEntry program _ _))
     (by decide),
   fun _ _ => rfl⟩

theorem correct : Correct program entry negdf2Sem := verified.correct"#,
        ),
        "multi3" => (
            "Builtins.Multi3",
            "Sbpf Builtins Builtins.Mul64",
            r#"theorem verified : Verified program entry (multi3Sem.withBound bound) :=
  show Verified _ _ { multi3Spec with cuBound := bound } from
  ⟨by
    vcgen_unfold [multi3Spec, bound, entry]
    simp only [← BitVec.shiftLeft_add_distrib]
    with_reducible exact multi3_core _ _ _ _,
   Float.feasible_of_entryState (cu := 1000)
     (callEntry_frameOk (Float.entryState_callEntry program _ _)) (by decide),
   fun _ _ => rfl⟩

theorem correct : Correct program entry multi3Sem := verified.correct"#,
        ),
        _ => return None,
    })
}

const GEDF2: &str = r#"def implSpec : Spec := { gedf2ImplSpec with cuBound := bound }

theorem impl : Satisfies program entry implSpec := by
  vcgen_tac [implSpec, gedf2ImplSpec, gedf2Spec, bound, entry, cmpGtGe]

theorem verified : Verified program entry (gedf2Sem.withBound bound) :=
  show Verified _ _ { gedf2Spec with cuBound := bound } from {
  sat := impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [implSpec, gedf2ImplSpec] at h
      simp only [gedf2Spec, h]
      exact ⟨cmpGtGe_range _ _, cmpGtGe_ge _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry program _ _)) (by decide)
  cuIndep := fun _ _ => rfl }

theorem correct : Correct program entry gedf2Sem := verified.correct"#;

const GTDF2: &str = r#"def implSpec : Spec := { gtdf2ImplSpec with cuBound := bound }

theorem impl : Satisfies program entry implSpec := by
  vcgen_tac [implSpec, gtdf2ImplSpec, gtdf2Spec, bound, entry, cmpGtGe]

theorem verified : Verified program entry (gtdf2Sem.withBound bound) :=
  show Verified _ _ { gtdf2Spec with cuBound := bound } from {
  sat := impl.mono (fun _ h => h)
    (fun s s' _ h => by
      simp only [implSpec, gtdf2ImplSpec] at h
      simp only [gtdf2Spec, h]
      exact ⟨cmpGtGe_range _ _, cmpGtGe_gt _ _⟩)
    (fun _ _ _ h => h) (fun _ _ => Nat.le_refl _)
  feasible := feasible_of_entryState (cu := 1000)
    (callEntry_frameOk (entryState_callEntry program _ _)) (by decide)
  cuIndep := fun _ _ => rfl }

theorem correct : Correct program entry gtdf2Sem := verified.correct"#;

/// Whether `name` is a memory libcall (its bound charges `memOpCost n`).
fn is_mem(name: &str) -> bool {
    matches!(name, "memcpy" | "memmove" | "memset" | "memcmp" | "bcmp")
}

/// The strategies to try on a copy of `name` with this shape (in order), or
/// why it cannot be proved by this tool.
pub fn plan(name: &str, shape: &Shape) -> Result<Vec<Strategy>, String> {
    let sts = shape.strategies(is_mem(name))?;
    if template(name).is_none() {
        return Err(format!(
            "no generated proof for {name} (its harness proof cuts at join nodes with \
             invariants over the harness's registers)"
        ));
    }
    Ok(sts)
}

/// The proof module of one copy by strategy `st` (one of [`plan`]'s).
pub fn proof_module(
    ns: &str,
    name: &str,
    at: u64,
    shape: &Shape,
    st: &Strategy,
    so: &str,
) -> Result<String, String> {
    let (import, open, proof) = template(name).ok_or(format!("no template for {name}"))?;
    let m = module_name(name, at);
    let proof = proof.replace("ANNOT", &st.annot());
    let (how, heartbeats) = match st {
        Strategy::LoopFree => (
            format!(
                "loop-free, the longest path through it ({} instructions)",
                shape.longest
            ),
            "",
        ),
        Strategy::Unroll { fuel } => (
            format!("its loops unrolled, at most {fuel} instructions per path"),
            "set_option maxHeartbeats 1000000\n\n",
        ),
    };
    Ok(format!(
        "import {import}
import {ns}.Program

/-! Generated by `xtask prove-so` (xtask/src/prove_so.rs) from `{so}`. Do not edit.

The copy of `{sym}` at slot {at} ({slots} slots) meets `{name}Sem`, the semantics the harness
build meets, within its own bound: {how}{sys}. -/

namespace {ns}.{m}

open {open}

{heartbeats}/-- The copy's entry slot. -/
abbrev entry : Nat := {at}

/-- The copy's CU bound, from its CFG. -/
def bound : State → Nat := {bound}

{proof}

end {ns}.{m}

#print axioms {ns}.{m}.correct
",
        sym = verify_so::symbol(name),
        slots = shape.slots,
        sys = if is_mem(name) && shape.syscall_sites > 0 {
            ", plus `memOpCost n` per syscall"
        } else {
            ""
        },
        bound = shape.bound(is_mem(name), st),
    ))
}

/// The outcome of one copy.
#[derive(Debug, PartialEq)]
pub enum Outcome {
    Proved,
    /// The first error Lake printed (the goal it could not close).
    Failed(String),
    /// Axioms outside [`ALLOWED_AXIOMS`].
    BadAxioms(Vec<String>),
    Unsupported(String),
    /// Written, Lake not run (`--no-lake`).
    Written,
}

/// The axioms `#print axioms` lists in `out` (Lean prints
/// `'X' depends on axioms: [a, b]`, or `does not depend on any axioms`).
pub fn axioms_in(out: &str) -> Option<Vec<String>> {
    if out.contains("does not depend on any axioms") {
        return Some(Vec::new());
    }
    let (_, rest) = out.split_once("depends on axioms: [")?;
    let list = rest.split(']').next()?;
    Some(
        list.split(',')
            .map(|a| a.trim().to_string())
            .filter(|a| !a.is_empty())
            .collect(),
    )
}

/// The first `error` of Lake's output, with the lines that follow it (the goal).
pub fn first_error(out: &str) -> String {
    let lines: Vec<&str> = out.lines().collect();
    let Some(k) = lines.iter().position(|l| l.contains("error")) else {
        return lines
            .iter()
            .rev()
            .take(5)
            .rev()
            .cloned()
            .collect::<Vec<_>>()
            .join("\n");
    };
    lines[k..]
        .iter()
        .take(25)
        .cloned()
        .collect::<Vec<_>>()
        .join("\n")
}

fn lake_build(lean_dir: &Path, module: &str) -> Result<(bool, String), String> {
    let out = Command::new("lake")
        .args(["build", module])
        .env("LEAN_NUM_THREADS", "3")
        .current_dir(lean_dir)
        .output()
        .map_err(|e| format!("lake: {e}"))?;
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok((out.status.success(), text))
}

/// Build `module` and judge it: proved when Lake succeeds and `#print axioms`
/// lists only [`ALLOWED_AXIOMS`].
fn build_outcome(lean_dir: &Path, module: &str) -> Result<Outcome, String> {
    let (ok, out) = lake_build(lean_dir, module)?;
    Ok(match (ok, axioms_in(&out)) {
        (false, _) => Outcome::Failed(first_error(&out)),
        (true, None) => Outcome::Failed("no `#print axioms` output".into()),
        (true, Some(ax)) => {
            let bad: Vec<String> = ax
                .into_iter()
                .filter(|a| !ALLOWED_AXIOMS.contains(&a.as_str()))
                .collect();
            if bad.is_empty() {
                Outcome::Proved
            } else {
                Outcome::BadAxioms(bad)
            }
        }
    })
}

pub struct Options {
    pub so: PathBuf,
    pub proved: PathBuf,
    pub name: Option<String>,
    pub only: Option<Vec<String>>,
    pub lake: bool,
    /// The linker's listing: find the copies by name (exact).
    pub asm: Option<PathBuf>,
}

/// `xtask prove-so`; whether every copy was proved (`Err`: it could not run).
pub fn main(root: &Path, o: &Options) -> Result<bool, String> {
    let p = verify_so::load_proved(&o.proved)?;
    let bytes = std::fs::read(&o.so).map_err(|e| format!("{}: {e}", o.so.display()))?;
    if bytes.len() < 52 || u32::from_le_bytes(bytes[48..52].try_into().unwrap()) != 3 {
        return Err(format!(
            "{}: not an sBPF v3 ELF (e_flags must be 3)",
            o.so.display()
        ));
    }
    let elf = elf::parse(&bytes)?;
    let file =
        o.so.file_name()
            .map_or(String::new(), |n| n.to_string_lossy().into_owned());
    let stem =
        o.so.file_stem()
            .map_or("Program".into(), |n| n.to_string_lossy().into_owned());
    let name = o.name.clone().unwrap_or_else(|| lean_name(&stem));
    let ns = format!("ProveSo.{name}");
    let lean_dir = root.join("lean");
    let dir = lean_dir.join("ProveSo").join(&name);
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let header = format!(
        "/-! Generated by `xtask prove-so` (xtask/src/prove_so.rs) from\n`{file}`. Do not edit. -/"
    );
    let program = extract::program_lean_in(&bytes, &elf.text, elf.vaddr, &header, &ns);
    let pf = dir.join("Program.lean");
    std::fs::write(&pf, program).map_err(|e| format!("{}: {e}", pf.display()))?;

    let mut cs: Vec<(Copy, Vec<String>)> = match &o.asm {
        Some(asm) => {
            let (l, lay) = verify_so::load_listing(asm, &elf.text, elf.vaddr, elf.entry)?;
            copies_named(&p, &elf.text, &l, &lay)
        }
        None => copies(&p, &elf.text, elf.vaddr, elf.entry)
            .into_iter()
            .map(|c| (c, Vec::new()))
            .collect(),
    };
    if let Some(only) = &o.only {
        cs.retain(|((n, _), _)| only.contains(n));
    }
    println!(
        "{}: {} libcall copies differ from the proved bodies; proofs in {}",
        o.so.display(),
        cs.len(),
        dir.display()
    );
    match &o.asm {
        Some(asm) => println!("copies by name ({}): exact", asm.display()),
        None => println!(
            "BEST EFFORT (no --asm): copies found by likeness and by their memory syscalls; a \
             copy changed beyond recognition is missed. Pass the linker's listing (--asm)."
        ),
    }
    if o.lake && !cs.is_empty() {
        let (ok, out) = lake_build(&lean_dir, &format!("{ns}.Program"))?;
        if !ok {
            return Err(format!(
                "lake build {ns}.Program failed:\n{}",
                first_error(&out)
            ));
        }
    }
    let mut results = Vec::new();
    for ((n, at), helpers) in &cs {
        let shape = Shape::of(&elf.text, *at).ok_or("a body leaves the text")?;
        let mut how = String::new();
        let outcome = match plan(n, &shape) {
            Err(_) if shape.calls && !helpers.is_empty() => Outcome::Unsupported(format!(
                "calls {} (needs a call summary)",
                helpers.join(", ")
            )),
            Err(why) => Outcome::Unsupported(why),
            Ok(sts) => {
                let m = module_name(n, *at);
                let f = dir.join(format!("{m}.lean"));
                let mut outcome = Outcome::Written;
                let mut tried = Vec::new();
                for st in &sts {
                    let src = proof_module(&ns, n, *at, &shape, st, &file)?;
                    std::fs::write(&f, src).map_err(|e| format!("{}: {e}", f.display()))?;
                    how = match st {
                        Strategy::LoopFree => "loop-free".into(),
                        Strategy::Unroll { fuel } => format!("unrolled, fuel {fuel}"),
                    };
                    if !o.lake {
                        break;
                    }
                    tried.push(how.clone());
                    outcome = build_outcome(&lean_dir, &format!("{ns}.{m}"))?;
                    if outcome == Outcome::Proved {
                        break;
                    }
                }
                if let (Outcome::Failed(e), true) = (&outcome, tried.len() > 1) {
                    outcome = Outcome::Failed(format!("tried {}; last: {e}", tried.join(", ")));
                }
                outcome
            }
        };
        let sym = verify_so::symbol(n);
        match &outcome {
            Outcome::Proved => println!(
                "  {sym:<14} slot {at:<6} PROVED     {ns}.{}.correct ({} slots, {how})",
                module_name(n, *at),
                shape.slots,
            ),
            Outcome::Written => println!(
                "  {sym:<14} slot {at:<6} written    {ns}.{}",
                module_name(n, *at)
            ),
            Outcome::Unsupported(why) => {
                println!("  {sym:<14} slot {at:<6} unsupported: {why}")
            }
            Outcome::BadAxioms(a) => {
                println!("  {sym:<14} slot {at:<6} FAILED     axioms {a:?}")
            }
            Outcome::Failed(e) => {
                println!("  {sym:<14} slot {at:<6} FAILED");
                for l in e.lines() {
                    println!("      {l}");
                }
            }
        }
        results.push(outcome);
    }
    let count = |f: fn(&Outcome) -> bool| results.iter().filter(|r| f(r)).count();
    println!(
        "{} proved, {} failed, {} unsupported{}",
        count(|r| matches!(r, Outcome::Proved)),
        count(|r| matches!(r, Outcome::Failed(_) | Outcome::BadAxioms(_))),
        count(|r| matches!(r, Outcome::Unsupported(_))),
        if o.lake {
            String::new()
        } else {
            format!(", {} written", count(|r| matches!(r, Outcome::Written)))
        }
    );
    Ok(results
        .iter()
        .all(|r| matches!(r, Outcome::Proved | Outcome::Written)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ins(op: u8, regs: u8, off: i16, imm: i32) -> [u8; 8] {
        let mut i = [0u8; 8];
        i[0] = op;
        i[1] = regs;
        i[2..4].copy_from_slice(&off.to_le_bytes());
        i[4..8].copy_from_slice(&imm.to_le_bytes());
        i
    }
    const EXIT: [u8; 8] = [0x95, 0, 0, 0, 0, 0, 0, 0];

    /// The harness's `memset` (Builtins/Mem/Memset.lean).
    fn memset() -> Vec<u8> {
        [
            ins(0xbf, 0x16, 0, 0),                        // 0: r6 = r1
            ins(0x25, 0x03, 5, 2),                        // 1: if r3 > 2 goto 7
            ins(0x15, 0x03, 7, 0),                        // 2: if r3 == 0 goto 10
            ins(0x73, 0x26, 0, 0),                        // 3: *(u8 *)(r6 + 0) = w2
            ins(0x55, 0x03, 5, 2),                        // 4: if r3 != 2 goto 10
            ins(0x73, 0x26, 1, 0),                        // 5: *(u8 *)(r6 + 1) = w2
            ins(0x05, 0, 3, 0),                           // 6: goto 10
            ins(0x57, 0x02, 0, 0xff),                     // 7: r2 &= 0xff
            ins(0xbf, 0x61, 0, 0),                        // 8: r1 = r6
            ins(0x85, 0, 0, generate::SYS_MEMSET as i32), // 9: call sol_memset_
            ins(0xbf, 0x60, 0, 0),                        // 10: r0 = r6
            EXIT,                                         // 11
        ]
        .concat()
    }

    #[test]
    fn loop_free_shape_and_bound() {
        let s = Shape::of(&memset(), 0).unwrap();
        // Longest: the inline n = 2 path, 0..6, 10, 11 = 9; the syscall path is 7.
        assert_eq!(
            s,
            Shape {
                slots: 12,
                has_loop: false,
                calls: false,
                longest: 9,
                cycle: 0,
                syscalls: 1,
                syscall_sites: 1,
                syscall_in_cycle: false,
            }
        );
        let st = s.strategies(true).unwrap().remove(0);
        assert_eq!(st, Strategy::LoopFree);
        assert_eq!(st.annot(), "{}");
        assert_eq!(
            s.bound(true, &st),
            "fun s => 9 + 1 * memOpCost (s.regs 3).toNat"
        );
        assert_eq!(s.bound(false, &st), "fun _ => 9");
    }

    #[test]
    fn lddw_counts_one_instruction() {
        let t = [ins(0x18, 1, 0, 5), ins(0, 0, 0, 0), EXIT].concat();
        let s = Shape::of(&t, 0).unwrap();
        assert_eq!((s.slots, s.longest), (3, 2));
    }

    #[test]
    fn loops_and_calls() {
        // 0: r1 += 1; 1: if r1 != 5 goto 0; 2: exit
        let t = [ins(0x07, 1, 0, 1), ins(0x55, 1, -2, 5), EXIT].concat();
        let s = Shape::of(&t, 0).unwrap();
        assert!(s.has_loop && !s.calls);
        // Without the back edge: 0, 1, 2 (3 instructions); the cycle 0, 1 (2).
        assert_eq!((s.longest, s.cycle), (3, 2));
        // A memory libcall's loop is unrolled for 1..3 more trips; a float's is not.
        let sts = plan("memset", &s).unwrap();
        assert_eq!(
            sts,
            [5, 7, 9].map(|fuel| Strategy::Unroll { fuel }).to_vec()
        );
        assert_eq!(sts[0].annot(), "{ fuel := 5 }");
        assert_eq!(s.bound(true, &sts[0]), "fun _ => 5");
        let m = proof_module("ProveSo.X", "memset", 0, &s, &sts[0], "x.so").unwrap();
        assert!(m.contains("mem_vcgen (a := { fuel := 5 })"));
        assert!(m.contains("set_option maxHeartbeats 1000000"));
        let e = plan("floatundidf", &s).unwrap_err();
        assert!(e.contains("loop"));
        // A syscall on the loop: its count per path is unbounded.
        let t = [
            ins(0x85, 0, 0, generate::SYS_MEMSET as i32),
            ins(0x55, 1, -2, 5),
            EXIT,
        ]
        .concat();
        let s = Shape::of(&t, 0).unwrap();
        assert!(s.syscall_in_cycle);
        assert!(plan("memset", &s).unwrap_err().contains("loop"));
        // 0: call +1 (slot 2); 1: exit; 2: exit
        let t = [ins(0x85, 0x10, 0, 1), EXIT, EXIT].concat();
        let s = Shape::of(&t, 0).unwrap();
        assert!(s.calls && !s.has_loop);
        assert!(plan("memset", &s).unwrap_err().contains("call"));
    }

    #[test]
    fn module_text() {
        let s = Shape::of(&memset(), 0).unwrap();
        let m = proof_module(
            "ProveSo.Heavy",
            "memset",
            5452,
            &s,
            &Strategy::LoopFree,
            "prog.so",
        )
        .unwrap();
        assert!(m.starts_with("import Builtins.Mem.Memset\nimport ProveSo.Heavy.Program\n"));
        assert!(m.contains("namespace ProveSo.Heavy.Memset5452\n"));
        assert!(m.contains("abbrev entry : Nat := 5452\n"));
        assert!(
            m.contains("def bound : State → Nat := fun s => 9 + 1 * memOpCost (s.regs 3).toNat\n")
        );
        assert!(m.contains("theorem correct : Correct program entry memsetSem"));
        assert!(m.ends_with("#print axioms ProveSo.Heavy.Memset5452.correct\n"));
        assert!(m.contains("mem_vcgen (a := {})") && !m.contains("ANNOT"));
        assert!(!m.contains("maxHeartbeats"));
        let e = plan("adddf3", &s).unwrap_err();
        assert!(e.contains("no generated proof"));
    }

    #[test]
    fn every_template_names_its_bound_and_entry() {
        for n in [
            "memset",
            "memmove",
            "memcpy",
            "floatundidf",
            "fixunsdfdi",
            "gedf2",
            "gtdf2",
            "negdf2",
            "multi3",
        ] {
            let (_, _, p) = template(n).unwrap();
            assert!(p.contains("program entry"), "{n}");
            // The symbolic execution must see the entry slot as a literal (the
            // decode simproc), so the simp set unfolds `entry` with the bound.
            assert!(p.contains("bound, entry"), "{n}");
            assert!(
                p.contains(&format!("theorem correct : Correct program entry {n}Sem")),
                "{n}"
            );
        }
    }

    #[test]
    fn names() {
        assert_eq!(module_name("memset", 12), "Memset12");
        assert_eq!(module_name("adddf3", 7), "Adddf37");
        assert_eq!(lean_name("libcorpus_heavy"), "LibcorpusHeavy");
        assert_eq!(lean_name("heavy-O2-ltofat"), "HeavyO2Ltofat");
        assert_eq!(lean_name("9x"), "P9x");
    }

    #[test]
    fn axiom_lines() {
        assert_eq!(
            axioms_in("'A.correct' depends on axioms: [propext, Classical.choice, Quot.sound]\n"),
            Some(vec![
                "propext".into(),
                "Classical.choice".into(),
                "Quot.sound".into()
            ])
        );
        assert_eq!(
            axioms_in("'A.correct' does not depend on any axioms"),
            Some(vec![])
        );
        assert_eq!(axioms_in("nothing"), None);
        assert_eq!(
            axioms_in("'A' depends on axioms: [propext, sorryAx]"),
            Some(vec!["propext".into(), "sorryAx".into()])
        );
    }

    #[test]
    fn first_error_keeps_the_goal() {
        let out = "info: a\nerror: X.lean:3:4: unsolved goals\n⊢ False\nmore";
        assert!(first_error(out).starts_with("error: X.lean:3:4"));
        assert!(first_error(out).contains("⊢ False"));
    }

    #[test]
    fn named_copies_are_exact() {
        // The proved memset returns 1. The program: entrypoint (0) calls memset
        // (2: r0 = 2, differs) and fill (4: calls sol_memset_, not a libcall).
        let p = verify_so::Proved {
            text: [ins(0xb7, 0, 0, 1), EXIT].concat(),
            so_sha256: String::new(),
            entries: vec![("memset".into(), 0)],
        };
        let prog = [
            ins(0x85, 0x10, 0, 1), // 0: call memset
            ins(0x85, 0x10, 0, 2), // 1: call fill
            ins(0xb7, 0, 0, 2),    // 2: memset
            EXIT,
            ins(0x85, 0, 0, generate::SYS_MEMSET as i32), // 4: fill
            EXIT,
        ]
        .concat();
        let asm = "\t.text\nentrypoint:\n\tcall memset\n\tcall fill\nmemset:\n\tr0 = 2\n\texit\nfill:\n\tcall 930151202\n\texit\n";
        assert_eq!(generate::SYS_MEMSET, 930151202);
        let l = crate::listing::parse(asm).unwrap();
        let lay = crate::listing::layout(&l, &prog, 0x1_0000_0000, 0).unwrap();
        // By name: memset at 2 only; fill's syscall does not make it a copy.
        assert_eq!(
            copies_named(&p, &prog, &l, &lay),
            [(("memset".to_string(), 2), vec![])]
        );
        // By likeness (no listing), fill is taken for a memset copy too.
        assert!(copies(&p, &prog, 0x1_0000_0000, 0).contains(&("memset".to_string(), 4)));
        // The proved body under its name is not a copy to prove, a clone of it
        // that differs is.
        let prog = [
            ins(0x85, 0x10, 0, 1), // 0: call memset
            ins(0x85, 0x10, 0, 2), // 1: call memset.specialized.1
            ins(0xb7, 0, 0, 1),    // 2: memset
            EXIT,
            ins(0xb7, 0, 0, 3), // 4: memset.specialized.1
            EXIT,
        ]
        .concat();
        let asm = "\t.text\nentrypoint:\n\tcall memset\n\tcall memset.specialized.1\nmemset:\n\tr0 = 1\n\texit\nmemset.specialized.1:\n\tr0 = 3\n\texit\n";
        let l = crate::listing::parse(asm).unwrap();
        let lay = crate::listing::layout(&l, &prog, 0x1_0000_0000, 0).unwrap();
        assert_eq!(
            copies_named(&p, &prog, &l, &lay),
            [(("memset".to_string(), 4), vec![])]
        );
    }

    #[test]
    fn syscall_marks_memory_copies() {
        // Function at 0 calls sol_memset_: a memset copy, though nothing resembles it.
        let p = verify_so::Proved {
            text: [ins(0xb7, 0, 0, 1), EXIT].concat(),
            so_sha256: String::new(),
            entries: vec![("memset".into(), 0)],
        };
        let prog = [ins(0x85, 0, 0, generate::SYS_MEMSET as i32), EXIT].concat();
        assert_eq!(
            copies(&p, &prog, 0x1_0000_0000, 0),
            [("memset".to_string(), 0)]
        );
        // The proved body itself is not a copy to prove.
        assert!(copies(&p, &p.text, 0x1_0000_0000, 0).is_empty());
    }
}
