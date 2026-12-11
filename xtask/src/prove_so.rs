//! `xtask prove-so`: prove a program's own copies of the libcalls.
//!
//! `verify-so` accepts a libcall copy when it is the proved harness body, byte
//! for byte; that a theorem then covers it is an argument, not a Lean proof. A
//! program built with other flags (opt-level, overflow checks, LTO mode)
//! compiles the libcalls differently (CONTRIBUTING.md, "Verifying a program's
//! libcalls"). Every copy must meet its libcall's semantics, `<name>Sem`
//! (`Builtins/Correct.lean`). This task states that as a Lean theorem,
//! `Correct <program> <slot> <name>Sem`, writes its proof, and runs Lake on it:
//!
//! 1. find the copies: with the program's listing (`--asm`), every function
//!    it names as a libcall ([`verify_so::check_named`], exact); without it,
//!    the functions `verify-so` reports as a proved or different copy
//!    ([`verify_so::check`]), plus every function whose body calls a memory
//!    syscall (`sol_memset_` for `memset`, ...), which finds the small memory
//!    libcalls the similarity heuristic misses (best effort);
//! 2. write the program as `lean/ProveSo/<Name>/Program.lean` (as
//!    `verify-so --lean` does);
//! 3. for each copy, compare its code and its callees' with the proved codes
//!    ([`substitutions`]). Every builtin is proved for any program that holds
//!    its code (`<name>_correct_at`, CONTRIBUTING.md, "Proofs about a
//!    builtin's own code"), so:
//!    * a copy of the proved code (its calls reaching the proved callees) is
//!      proved by that theorem, with `Contains` for the copy and its callees
//!      and `CallsTo` for its call sites decided on the program
//!      ([`correct_at_args`]): nothing is re-run;
//!    * otherwise, the builtin's own proof is re-run on the copy: its proof
//!      modules are re-elaborated with the copy's code (and any differing
//!      callee's) in place of `Builtins.Generated.Code.<name>`
//!      ([`lean_tree::copy_tree`]), without the theorems about the code that
//!      its `_correct_at` does not use (`lean/ProveSoDeps.lean`), and that
//!      theorem is applied as above. It holds when the copy runs the same proof: the
//!      cut points at the same offsets, within the harness's CU bound. It is
//!      tried only when the copy calls at the proved code's call sites and
//!      loops where it does ([`rerun_gate`]);
//!    * failing that, the libcall's template ([`template`], nine libcalls):
//!      its canonical proof script with the copy's own bound from its CFG
//!      ([`Shape::bound`]), for loop-free copies and memory copies whose
//!      inline loops beside the syscall unroll;
//! 4. build each proof module with Lake, one at a time, and report it proved
//!    (`#print axioms` showing only the allowed axioms) or failed, with the
//!    first error (the goal Lean could not close).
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
    lean_tree,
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
    /// syscall in a loop and a syscall elsewhere (a memory libcall, whose
    /// inline loops, below the syscall's threshold, run at most twice), the loops unrolled by symbolic execution within `fuel`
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
        if self.syscall_sites == 0 {
            // No syscall: the loops do all the work, for every length, so no
            // fuel covers them (unrolling them only times out).
            return Err(
                "its loops copy, set or compare every byte, with no syscall (they \
                        need invariants at their loop headers)"
                    .into(),
            );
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

/// The copies of `prog` without the listing (module doc, step 1): the
/// functions that are a proved body, those `verify-so` reports as a different
/// copy, and every function whose body calls a memory syscall.
pub fn copies(p: &verify_so::Proved, prog: &[u8], vaddr: u64, entry: u64) -> Vec<Copy> {
    let r = verify_so::check(p, prog, vaddr, entry);
    let mut out: BTreeSet<Copy> = BTreeSet::new();
    let mut proved_slots: BTreeSet<u64> = BTreeSet::new();
    for (n, st) in &r.rows {
        match st {
            Status::Different(d, f) => {
                out.extend(d.iter().map(|(s, _)| (n.clone(), *s)));
                out.extend(f.iter().map(|s| (n.clone(), *s)));
                proved_slots.extend(f);
            }
            Status::Proved(f) => {
                out.extend(f.iter().map(|s| (n.clone(), *s)));
                proved_slots.extend(f);
            }
            Status::Absent => {}
        }
    }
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
    out.into_iter().collect()
}

/// The copies of `prog` by name (`--asm`): every function the listing names
/// as a libcall ([`verify_so::check_named`]), with the helpers it calls.
pub fn copies_named(
    p: &verify_so::Proved,
    prog: &[u8],
    l: &crate::listing::Listing,
    lay: &crate::listing::Layout,
) -> Vec<(Copy, Vec<String>)> {
    let r = verify_so::check_named(p, prog, l, lay);
    let mut out = Vec::new();
    for (n, st) in r.rows {
        if let verify_so::Named::Different(cs) | verify_so::Named::Proved(cs) = st {
            for c in cs {
                out.push(((n.clone(), c.at), c.helpers));
            }
        }
    }
    out
}

/// The codes a copy's proof must substitute for the proved ones: the copy's
/// own (`name` at `at`) and, recursively, each callee's, wherever it is not the
/// proved code ([`extract::code_of`]: the same bytes, a call's `imm` aside), as
/// (builtin, slot in `prog`); empty for a copy that is the proved code with
/// the proved callees. With `force`, the copy's own code is substituted even
/// when it is the proved one (a self-test of the re-run). `Err` when the
/// copy's calls are not at the proved code's call sites (the proofs state the
/// call sites).
pub fn substitutions(
    p: &verify_so::Proved,
    prog: &[u8],
    name: &str,
    at: u64,
    force: bool,
) -> Result<BTreeMap<String, u64>, String> {
    fn go(
        p: &verify_so::Proved,
        prog: &[u8],
        name: &str,
        at: u64,
        force: bool,
        out: &mut BTreeMap<String, u64>,
    ) -> Result<(), String> {
        let e = p
            .entries
            .iter()
            .find(|(n, _)| n == name)
            .ok_or(format!("{name}: no proved entry"))?
            .1;
        let hc = extract::code_of(&p.text, e)?;
        let pc = extract::code_of(prog, at)?;
        let sites = |c: &extract::CodeOf| c.calls.iter().map(|x| x.0).collect::<Vec<_>>();
        if sites(&hc) != sites(&pc) {
            return Err(format!(
                "{}'s copy at slot {at} calls at offsets {:?}, the proved code at {:?} (the \
                 proofs state the call sites)",
                verify_so::symbol(name),
                sites(&pc),
                sites(&hc)
            ));
        }
        if force || hc.bytes != pc.bytes {
            if out.get(name).is_some_and(|&s| s != at) {
                return Err(format!(
                    "two different copies of {} (slots {} and {at}) in one proof",
                    verify_so::symbol(name),
                    out[name]
                ));
            }
            out.insert(name.to_string(), at);
        }
        for ((_, ht), (_, pt)) in hc.calls.iter().zip(&pc.calls) {
            let callee = p
                .entries
                .iter()
                .find(|(_, e)| e == ht)
                .ok_or(format!("{name}: a proved call reaches no builtin"))?
                .0
                .clone();
            go(p, prog, &callee, *pt, false, out)?;
        }
        Ok(())
    }
    let mut out = BTreeMap::new();
    go(p, prog, name, at, force, &mut out)?;
    Ok(out)
}

/// The back edges of the body at `at`, as offsets from `at`.
fn loop_offsets(text: &[u8], at: u64) -> BTreeSet<(u64, u64)> {
    back_edges(text, at)
        .into_iter()
        .map(|(u, h)| (u - at, h - at))
        .collect()
}

/// Whether the builtin's own proof can be re-run on a copy that substitutes
/// `subst`: each substituted code must loop where the proved one does (its
/// proof cuts every loop at fixed offsets; on a loop elsewhere the symbolic
/// execution would unroll it without end).
pub fn rerun_gate(
    p: &verify_so::Proved,
    prog: &[u8],
    subst: &BTreeMap<String, u64>,
) -> Result<(), String> {
    for (n, &at) in subst {
        let e = p.entries.iter().find(|(m, _)| m == n).map(|x| x.1);
        let Some(e) = e else { continue };
        let (h, c) = (loop_offsets(&p.text, e), loop_offsets(prog, at));
        if h != c {
            return Err(format!(
                "{}'s copy at slot {at} {} where the proved code {} (its proof cuts the proved \
                 code's loops)",
                verify_so::symbol(n),
                if c.is_empty() {
                    "has no loop".to_string()
                } else {
                    format!("loops (back edges at offsets {c:?})")
                },
                if h.is_empty() {
                    "has none".to_string()
                } else {
                    format!("loops at {h:?}")
                }
            ));
        }
    }
    Ok(())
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
            "Builtins.Mem.Memset.General",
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
            "Builtins.Mem.Memmove.General",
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
            "Builtins.Mem.Memcpy.General",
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
            "Builtins.Float.Floatundidf.General",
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
            "Builtins.Float.Fixunsdfdi.General",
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
                    "Builtins.Float.Gedf2.General",
                    "Sbpf Builtins.Float Ieee754.Binary64",
                    GEDF2,
                )
            } else {
                (
                    "Builtins.Float.Gtdf2.General",
                    "Sbpf Builtins.Float Ieee754.Binary64",
                    GTDF2,
                )
            }
        }
        "negdf2" => (
            "Builtins.Float.Negdf2.General",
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
            "Builtins.Multi3.General",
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
        return Err(format!("no template for {}", verify_so::symbol(name)));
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

/// The facts (Lean theorems) and the arguments that apply `ca` (a builtin's
/// `_correct_at`) to the program `prog` (Lean name `program`) at slot `at`:
/// `Contains` for the copy and each callee, `CallsTo` for each call site,
/// read off the theorem's binders, with each slot taken from the program's
/// calls. `entry` names `at`.
pub fn correct_at_args(
    idx: &lean_tree::Index,
    ca: &lean_tree::CorrectAt,
    prog: &[u8],
    at: u64,
    program: &str,
) -> Result<(Vec<String>, Vec<String>), String> {
    let target = |k: u64| -> Result<u64, String> {
        let i = slot(prog, at + k);
        if !is_internal_call(i) || i[0] != 0x85 {
            return Err(format!("no call at slot {at} + {k}"));
        }
        u64::try_from(at as i64 + k as i64 + 1 + imm(i) as i64)
            .map_err(|_| format!("the call at slot {at} + {k} leaves the text"))
    };
    let call_site = |ty: &str| -> Option<(u64, String)> {
        let r = ty.strip_prefix("CallsTo p (e + ")?;
        let (k, v) = r.split_once(") ")?;
        Some((k.trim().parse().ok()?, v.trim().to_string()))
    };
    let forall_sites = |ty: &str| -> Option<(String, String)> {
        let r = ty.strip_prefix("∀ k ∈ ")?;
        let (s, rest) = r.split_once(", ")?;
        let v = rest.strip_prefix("CallsTo p (e + k) ")?;
        Some((s.to_string(), v.trim().to_string()))
    };
    let code_of_ty = |ty: &str| -> Option<(String, String)> {
        let w: Vec<&str> = ty.split_whitespace().collect();
        match w.as_slice() {
            ["Contains", "p", v, c] => Some((v.to_string(), c.rsplit("Code.").next()?.to_string())),
            _ => None,
        }
    };
    // Each slot variable: `e` is the copy; a callee's from a call site.
    let mut vars: BTreeMap<String, String> = BTreeMap::new();
    vars.insert("e".into(), "entry".into());
    let mut sites: BTreeMap<String, (String, Vec<u64>)> = BTreeMap::new();
    for b in &ca.binders {
        if let Some((k, v)) = call_site(&b.ty) {
            vars.insert(v, target(k)?.to_string());
        } else if let Some((s, v)) = forall_sites(&b.ty) {
            let full = idx
                .resolve(&s, &ca.ns)
                .ok_or(format!("{}: cannot find {s}", ca.theorem))?;
            let ks = lean_tree::list_items(idx, &full)
                .filter(|ks| !ks.is_empty())
                .ok_or(format!("{}: cannot read the list {full}", ca.theorem))?;
            vars.insert(v.clone(), target(ks[0])?.to_string());
            sites.insert(s, (full, ks));
        }
    }
    let var = |v: &str| {
        vars.get(v)
            .cloned()
            .ok_or(format!("{}: no slot for `{v}`", ca.theorem))
    };
    let mut facts = Vec::new();
    let mut args = Vec::new();
    for b in &ca.binders {
        for n in &b.names {
            let ty = b.ty.as_str();
            if ty == "Program" {
                args.push(program.to_string());
            } else if ty == "Nat" {
                args.push(var(n)?);
            } else if let Some((v, c)) = code_of_ty(ty) {
                let at_v = var(&v)?;
                let f = format!("contains_{c}");
                facts.push(format!(
                    "/-- The program holds the code of `{c}` at slot {at_v}. -/\ntheorem {f} : \
                     Contains {program} {at_v} Builtins.Generated.Code.{c} :=\n  contains_of_chunks _ rfl \
                     (by decide) (by decide +kernel)"
                ));
                args.push(f);
            } else if let Some((k, v)) = call_site(ty) {
                let f = format!("calls_{k}");
                facts.push(format!(
                    "/-- The call at slot `entry + {k}` reaches slot {t}. -/\ntheorem {f} : \
                     CallsTo {program} (entry + {k}) {t} :=\n  callsTo_of_view _ _ _ (by decide +kernel)",
                    t = var(&v)?
                ));
                args.push(f);
            } else if let Some((s, v)) = forall_sites(ty) {
                let (full, ks) = &sites[&s];
                let f = format!("calls_{}", s.rsplit('.').next().unwrap_or(&s));
                let pat = vec!["rfl"; ks.len()].join(" | ");
                facts.push(format!(
                    "/-- The calls at slots `entry + k`, `k ∈ {s}`, reach slot {t}. -/\ntheorem {f} : \
                     ∀ k ∈ {full}, CallsTo {program} (entry + k) {t} := by\n  intro k hk\n  \
                     simp only [{full}, List.mem_cons, List.not_mem_nil, or_false] at hk\n  \
                     rcases hk with {pat} <;> exact callsTo_of_view _ _ _ (by decide +kernel)",
                    t = var(&v)?
                ));
                args.push(f);
            } else {
                return Err(format!("{}: cannot supply `({n} : {ty})`", ca.theorem));
            }
        }
    }
    Ok((facts, args))
}

/// The module that proves `Correct program entry <sem>` for a copy from the
/// builtin's `_correct_at` (`ca`), imported from `general` (its own module,
/// or the re-run's copy of it).
#[allow(clippy::too_many_arguments)]
pub fn correct_module(
    ns: &str,
    m: &str,
    general: &str,
    ca: &lean_tree::CorrectAt,
    facts: &[String],
    args: &[String],
    at: u64,
    about: &str,
    so: &str,
) -> String {
    let program = format!("{ns}.program");
    let view = if facts.iter().any(|f| f.contains("callsTo_of_view")) {
        format!(
            "/-- The text read a few bytes at a time, for `callsTo_of_view`. -/\ninstance : \
             TextView {program}.text := TextView.ofChunks _ _ _\n\n"
        )
    } else {
        String::new()
    };
    format!(
        "import {general}
import {ns}.Program

/-! Generated by `xtask prove-so` (xtask/src/prove_so.rs) from `{so}`. Do not edit.

{about} -/

namespace {ns}.{m}

open Sbpf

{view}/-- The copy's entry slot. -/
abbrev entry : Nat := {at}

{facts}

/-- The copy meets `{sem}`, the semantics every build of the libcall must meet:
`{thm}`. -/
theorem correct : Correct {program} entry {sem} :=
  {thm} {args}

end {ns}.{m}

#print axioms {ns}.{m}.correct
",
        facts = facts.join("\n\n"),
        sem = ca.sem,
        thm = ca.theorem,
        args = args.join(" "),
    )
}

/// `lean/ProveSoDeps.lean` on `ca`: the declarations its theorem uses.
fn theorem_deps(lean_dir: &Path, ca: &lean_tree::CorrectAt) -> Result<lean_tree::Deps, String> {
    let (ok, out) = lake(lean_dir, &["build", &ca.module])?;
    if !ok {
        return Err(format!(
            "lake build {} failed (build the proofs first: make lean):\n{}",
            ca.module,
            first_error(&out)
        ));
    }
    let out = Command::new("lake")
        .args([
            "env",
            "lean",
            "--run",
            "ProveSoDeps.lean",
            &ca.module,
            &ca.theorem,
        ])
        .current_dir(lean_dir)
        .output()
        .map_err(|e| format!("lake: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "ProveSoDeps.lean {}: {}",
            ca.theorem,
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    lean_tree::parse_deps(&String::from_utf8_lossy(&out.stdout))
}

/// A copy's code, as a `Builtins.Generated.Code.<name>` module of its own.
fn code_module_src(name: &str, prog: &[u8], at: u64, so: &str) -> Result<String, String> {
    let c = extract::code_of(prog, at)?;
    let mut be = c.bytes.clone();
    be.reverse();
    let hex: String = be.iter().map(|b| format!("{b:02x}")).collect();
    let hex = hex.trim_start_matches('0');
    Ok(format!(
        "import Builtins.Code

/-! Generated by `xtask prove-so` (xtask/src/prove_so.rs) from `{so}`. Do not edit. In place of
the harness's `Builtins/Generated/Code/{module}.lean`: the code of the program's copy of
`{sym}` at slot {at}, so that the builtin's proofs, re-elaborated against it, are about that
copy. -/

namespace Builtins.Generated.Code

/-- The code of the copy of `{sym}` at slot {at}: {slots} slots. -/
def {name} : Sbpf.Code where
  bytes := 0x{hex}
  len := {slots}

end Builtins.Generated.Code
",
        module = extract::code_module(name),
        sym = verify_so::symbol(name),
        slots = c.slots,
        hex = if hex.is_empty() { "0" } else { hex },
    ))
}

/// The outcome of one copy.
#[derive(Debug, PartialEq)]
pub enum Outcome {
    /// By `how` ([`How`]).
    Proved(How),
    /// The first error Lake printed (the goal it could not close).
    Failed(String),
    /// Axioms outside [`ALLOWED_AXIOMS`].
    BadAxioms(Vec<String>),
    Unsupported(String),
    /// Written, Lake not run (`--no-lake`).
    Written,
}

/// How a copy was proved.
#[derive(Debug, Clone, PartialEq)]
pub enum How {
    /// The proved code (and callees): the builtin's `_correct_at` applied.
    Same,
    /// The builtin's own proof re-run on the copy's code (`modules` re-elaborated).
    Rerun { modules: usize },
    /// The libcall's template ([`template`]) by this strategy.
    Template(String),
}

impl std::fmt::Display for How {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            How::Same => write!(f, "the proved code"),
            How::Rerun { modules } => write!(
                f,
                "its builtin's proof re-run on its code, {modules} modules"
            ),
            How::Template(s) => write!(f, "template, {s}"),
        }
    }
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

fn lake(lean_dir: &Path, args: &[&str]) -> Result<(bool, String), String> {
    let out = Command::new("lake")
        .args(args)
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
fn build_outcome(lean_dir: &Path, module: &str, how: How) -> Result<Outcome, String> {
    let (ok, out) = lake(lean_dir, &["build", module])?;
    Ok(match (ok, axioms_in(&out)) {
        (false, _) => Outcome::Failed(first_error(&out)),
        (true, None) => Outcome::Failed("no `#print axioms` output".into()),
        (true, Some(ax)) => {
            let bad: Vec<String> = ax
                .into_iter()
                .filter(|a| !ALLOWED_AXIOMS.contains(&a.as_str()))
                .collect();
            if bad.is_empty() {
                Outcome::Proved(how)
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
    /// Re-run the builtin's proof even on a copy of the proved code (a test of
    /// the re-run itself).
    pub rerun_same: bool,
}

/// The program to prove copies in: its text, where it is placed, and its
/// `Program.lean`.
struct Prog {
    text: Vec<u8>,
    vaddr: u64,
    entry: u64,
    lean: String,
}

fn program_of_so(bytes: &[u8], so: &Path, header: &str, ns: &str) -> Result<Prog, String> {
    if bytes.len() < 52 || u32::from_le_bytes(bytes[48..52].try_into().unwrap()) != 3 {
        return Err(format!(
            "{}: not an sBPF v3 ELF (e_flags must be 3)",
            so.display()
        ));
    }
    let elf = elf::parse(bytes)?;
    let lean = extract::program_lean_in(bytes, &elf.text, elf.vaddr, header, ns);
    Ok(Prog {
        text: elf.text,
        vaddr: elf.vaddr,
        entry: elf.entry,
        lean,
    })
}

/// A program already written as Lean (`verify-so --lean`, `lean/Builtins/Example/Program.lean`):
/// its text, `vaddr` and `soSha256`, re-written in namespace `ns`. Its ELF entry is not
/// recorded, so slot 0 stands for it (best effort finds functions from the calls anyway).
fn program_of_lean(src: &str, header: &str, ns: &str) -> Result<Prog, String> {
    let (text, sha) = verify_so::parse_program_lean(src)?;
    let vaddr = src
        .split_once("def vaddr : BitVec 64 := 0x")
        .and_then(|(_, r)| {
            let h: String = r.chars().take_while(char::is_ascii_hexdigit).collect();
            u64::from_str_radix(&h, 16).ok()
        })
        .ok_or("Program.lean: no `def vaddr : BitVec 64 := 0x...`")?;
    let lean = extract::program_lean_in(b"", &text, vaddr, header, ns)
        .replace(&extract::sha256_hex(b""), &sha);
    Ok(Prog {
        text,
        vaddr,
        entry: 0,
        lean,
    })
}

/// What one copy needs, before Lake runs.
struct Job<'a> {
    name: &'a str,
    at: u64,
    helpers: &'a [String],
    m: String,
}

/// `xtask prove-so`; whether every copy was proved (`Err`: it could not run).
pub fn main(root: &Path, o: &Options) -> Result<bool, String> {
    let p = verify_so::load_proved(&o.proved)?;
    let input = std::fs::read(&o.so).map_err(|e| format!("{}: {e}", o.so.display()))?;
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
    let prog = if o.so.extension().is_some_and(|x| x == "lean") {
        if o.asm.is_some() {
            return Err("--asm needs the .so, not its Lean text".into());
        }
        program_of_lean(&String::from_utf8_lossy(&input), &header, &ns)?
    } else {
        program_of_so(&input, &o.so, &header, &ns)?
    };
    let text = &prog.text;
    let pf = dir.join("Program.lean");
    std::fs::write(&pf, &prog.lean).map_err(|e| format!("{}: {e}", pf.display()))?;
    let idx = lean_tree::Index::read(&lean_dir)?;

    let mut cs: Vec<(Copy, Vec<String>)> = match &o.asm {
        Some(asm) => {
            let (l, lay) = verify_so::load_listing(asm, text, prog.vaddr, prog.entry)?;
            copies_named(&p, text, &l, &lay)
        }
        None => copies(&p, text, prog.vaddr, prog.entry)
            .into_iter()
            .map(|c| (c, Vec::new()))
            .collect(),
    };
    if let Some(only) = &o.only {
        cs.retain(|((n, _), _)| only.contains(n));
    }
    // Callees before their callers (a caller's proof needs its callees').
    let calls = |at: u64| {
        extract::code_of(text, at)
            .map(|c| c.calls.len())
            .unwrap_or(0)
    };
    cs.sort_by_key(|((n, at), _)| (calls(*at), n.clone(), *at));
    let differ = cs
        .iter()
        .filter(|((n, at), _)| !substitutions(&p, text, n, *at, false).is_ok_and(|s| s.is_empty()))
        .count();
    println!(
        "{}: {differ} libcall copies differ from the proved bodies, {} are the proved code; \
         proofs in {}",
        o.so.display(),
        cs.len() - differ,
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
        let (ok, out) = lake(&lean_dir, &["build", &format!("{ns}.Program")])?;
        if !ok {
            return Err(format!(
                "lake build {ns}.Program failed:\n{}",
                first_error(&out)
            ));
        }
    }
    let mut deps_cache: BTreeMap<String, lean_tree::Deps> = BTreeMap::new();
    let mut results: Vec<(Copy, Outcome)> = Vec::new();
    for ((n, at), helpers) in &cs {
        let job = Job {
            name: n,
            at: *at,
            helpers,
            m: module_name(n, *at),
        };
        let outcome = prove_one(
            &job,
            o,
            &p,
            text,
            &idx,
            &lean_dir,
            &dir,
            &ns,
            &file,
            &results,
            &mut deps_cache,
        )?;
        let sym = verify_so::symbol(n);
        match &outcome {
            Outcome::Proved(how) => {
                println!(
                    "  {sym:<14} slot {at:<6} PROVED     {ns}.{}.correct ({how})",
                    job.m
                )
            }
            Outcome::Written => println!("  {sym:<14} slot {at:<6} written    {ns}.{}", job.m),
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
        results.push(((n.clone(), *at), outcome));
    }
    let count = |f: fn(&Outcome) -> bool| results.iter().filter(|r| f(&r.1)).count();
    println!(
        "{} proved ({} the proved code, {} by re-running its proof, {} by a template), {} \
         failed, {} unsupported{}",
        count(|r| matches!(r, Outcome::Proved(_))),
        count(|r| matches!(r, Outcome::Proved(How::Same))),
        count(|r| matches!(r, Outcome::Proved(How::Rerun { .. }))),
        count(|r| matches!(r, Outcome::Proved(How::Template(_)))),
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
        .all(|r| matches!(r.1, Outcome::Proved(_) | Outcome::Written)))
}

/// Prove one copy: the proved code by its `_correct_at`; otherwise its
/// builtin's proof re-run on its code ([`substitutions`], [`rerun_gate`],
/// [`lean_tree::copy_tree`]), then its template's strategies, if it has one.
#[allow(clippy::too_many_arguments)]
fn prove_one(
    job: &Job,
    o: &Options,
    p: &verify_so::Proved,
    text: &[u8],
    idx: &lean_tree::Index,
    lean_dir: &Path,
    dir: &Path,
    ns: &str,
    file: &str,
    done: &[(Copy, Outcome)],
    deps_cache: &mut BTreeMap<String, lean_tree::Deps>,
) -> Result<Outcome, String> {
    let (n, at, m) = (job.name, job.at, &job.m);
    let f = dir.join(format!("{m}.lean"));
    let tree = dir.join(m);
    if tree.exists() {
        std::fs::remove_dir_all(&tree).map_err(|e| format!("{}: {e}", tree.display()))?;
    }
    let write = |src: &str| std::fs::write(&f, src).map_err(|e| format!("{}: {e}", f.display()));
    let sym = verify_so::symbol(n);
    let ca = lean_tree::find_correct_at(idx, n)?;
    let slots = body(text, at).map_or(0, |b| b.len());
    let mut why = Vec::new();
    // What was tried and failed: the re-run, the template's last strategy.
    let mut fails: Vec<(String, Outcome)> = Vec::new();
    match substitutions(p, text, n, at, o.rerun_same) {
        Ok(subst) if subst.is_empty() => {
            let (facts, args) = correct_at_args(idx, &ca, text, at, &format!("{ns}.program"))?;
            write(&correct_module(
                ns,
                m,
                &ca.module,
                &ca,
                &facts,
                &args,
                at,
                &format!(
                    "The copy of `{sym}` at slot {at} ({slots} slots) is the proved code, its calls \
                     reaching the proved callees, so `{}` applies.",
                    ca.theorem
                ),
                file,
            ))?;
            if !o.lake {
                return Ok(Outcome::Written);
            }
            return build_outcome(lean_dir, &format!("{ns}.{m}"), How::Same);
        }
        Ok(subst) => {
            let unproved: Vec<String> = subst
                .iter()
                .filter(|(c, &s)| (c.as_str(), s) != (n, at))
                .filter(|(c, &s)| {
                    done.iter().any(|((dn, ds), r)| {
                        dn == *c && *ds == s && !matches!(r, Outcome::Proved(_))
                    })
                })
                .map(|(c, s)| format!("{}'s copy at slot {s}", verify_so::symbol(c)))
                .collect();
            if !unproved.is_empty() {
                why.push(format!(
                    "calls {}, which {} not proved",
                    unproved.join(", "),
                    if unproved.len() == 1 { "is" } else { "are" }
                ));
            } else if let Err(e) = rerun_gate(p, text, &subst) {
                why.push(e);
            } else {
                // The builtin's own proof, re-elaborated with the copy's code.
                let mut code = BTreeMap::new();
                for (c, &s) in &subst {
                    code.insert(
                        format!("Builtins.Generated.Code.{}", extract::code_module(c)),
                        code_module_src(c, text, s, file)?,
                    );
                }
                if !deps_cache.contains_key(n) {
                    if !o.lake {
                        write(&format!(
                            "-- {sym}: the re-run needs the built proofs (run without --no-lake)\n"
                        ))?;
                        return Ok(Outcome::Written);
                    }
                    deps_cache.insert(n.to_string(), theorem_deps(lean_dir, &ca)?);
                }
                let prefix = format!("{ns}.{m}");
                let copied = lean_tree::copy_tree(idx, &deps_cache[n], &code, &prefix, &tree)?;
                let general = copied.get(&ca.module).cloned().unwrap_or(ca.module.clone());
                let (facts, args) = correct_at_args(idx, &ca, text, at, &format!("{ns}.program"))?;
                let subst_list: Vec<String> = subst
                    .iter()
                    .map(|(c, s)| format!("`{}` (slot {s})", verify_so::symbol(c)))
                    .collect();
                write(&correct_module(
                    ns,
                    m,
                    &general,
                    &ca,
                    &facts,
                    &args,
                    at,
                    &format!(
                        "The copy of `{sym}` at slot {at} ({slots} slots) is not the proved code. \
                         Its builtin's proof modules are re-elaborated under `{prefix}` with the \
                         code of {} in place of the harness's (`Builtins.Generated.Code.*`), each \
                         module as it is but for its imports and without the theorems about the \
                         code that `{}` does not use, so `{}` there is about this copy.",
                        subst_list.join(", "),
                        ca.theorem,
                        ca.theorem
                    ),
                    file,
                ))?;
                if !o.lake {
                    return Ok(Outcome::Written);
                }
                let how = How::Rerun {
                    modules: copied.len(),
                };
                match build_outcome(lean_dir, &format!("{ns}.{m}"), how)? {
                    Outcome::Proved(h) => return Ok(Outcome::Proved(h)),
                    other => fails.push(("re-run of its proof".to_string(), other)),
                }
            }
        }
        Err(e) => why.push(e),
    }
    // The template, with the copy's own bound.
    let shape = Shape::of(text, at).ok_or("a body leaves the text")?;
    match plan(n, &shape) {
        Err(e) => {
            if shape.calls && !job.helpers.is_empty() {
                why.push(format!("calls {}", job.helpers.join(", ")));
            } else {
                why.push(e);
            }
        }
        Ok(sts) => {
            let mut tried = Vec::new();
            let mut last = None;
            for st in &sts {
                write(&proof_module(ns, n, at, &shape, st, file)?)?;
                let how = match st {
                    Strategy::LoopFree => "loop-free".to_string(),
                    Strategy::Unroll { fuel } => format!("unrolled, fuel {fuel}"),
                };
                if !o.lake {
                    return Ok(Outcome::Written);
                }
                tried.push(how.clone());
                match build_outcome(lean_dir, &format!("{ns}.{m}"), How::Template(how))? {
                    Outcome::Proved(h) => return Ok(Outcome::Proved(h)),
                    other => last = Some((format!("template ({})", tried.join(", ")), other)),
                }
            }
            fails.extend(last);
        }
    }
    if fails.is_empty() {
        return Ok(Outcome::Unsupported(why.join("; ")));
    }
    let mut msg = String::new();
    if !why.is_empty() {
        msg.push_str(&format!("(not tried otherwise: {})\n", why.join("; ")));
    }
    for (what, r) in &fails {
        match r {
            Outcome::Failed(e) => {
                let e: Vec<&str> = e.lines().take(12).collect();
                msg.push_str(&format!("{what} failed:\n{}\n", e.join("\n")));
            }
            Outcome::BadAxioms(a) => msg.push_str(&format!("{what}: axioms {a:?}\n")),
            _ => {}
        }
    }
    Ok(Outcome::Failed(msg.trim_end().to_string()))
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
        // With no syscall the loop does all the work (upstream's `memcpy`):
        // unrolling cannot cover every length, so it is not tried.
        assert!(plan("memcpy", &s).unwrap_err().contains("every byte"));
        // 0: r1 += 1; 1: if r1 != 5 goto 0; 2: call sol_memset_; 3: exit
        let t = [
            ins(0x07, 1, 0, 1),
            ins(0x55, 1, -2, 5),
            ins(0x85, 0, 0, generate::SYS_MEMSET as i32),
            EXIT,
        ]
        .concat();
        let s = Shape::of(&t, 0).unwrap();
        assert_eq!((s.longest, s.cycle, s.syscall_sites), (4, 2, 1));
        // A memory libcall's inline loop (beside its syscall) is unrolled for
        // 1..3 more trips; a float's is not.
        let sts = plan("memset", &s).unwrap();
        assert_eq!(
            sts,
            [6, 8, 10].map(|fuel| Strategy::Unroll { fuel }).to_vec()
        );
        assert_eq!(sts[0].annot(), "{ fuel := 6 }");
        assert_eq!(
            s.bound(true, &sts[0]),
            "fun s => 6 + 1 * memOpCost (s.regs 3).toNat"
        );
        let m = proof_module("ProveSo.X", "memset", 0, &s, &sts[0], "x.so").unwrap();
        assert!(m.contains("mem_vcgen (a := { fuel := 6 })"));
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
        assert!(m.starts_with("import Builtins.Mem.Memset.General\nimport ProveSo.Heavy.Program\n"));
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
        assert!(e.contains("no template"));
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
        assert_eq!(
            substitutions(&p, &prog, "memset", 2, false).unwrap().len(),
            1
        );
        // By likeness (no listing), fill is taken for a memset copy too.
        assert!(copies(&p, &prog, 0x1_0000_0000, 0).contains(&("memset".to_string(), 4)));
        // The proved body under its name is a copy (of the proved code), and so
        // is a clone of it that differs.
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
            [
                (("memset".to_string(), 2), vec![]),
                (("memset".to_string(), 4), vec![])
            ]
        );
        assert!(substitutions(&p, &prog, "memset", 2, false)
            .unwrap()
            .is_empty());
        assert_eq!(
            substitutions(&p, &prog, "memset", 2, true).unwrap(),
            BTreeMap::from([("memset".to_string(), 2)])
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
        // The proved body itself is a copy, of the proved code.
        assert_eq!(
            copies(&p, &p.text, 0x1_0000_0000, 0),
            [("memset".to_string(), 0)]
        );
    }
    /// The proved `__f` (slot 0) calls `__g` (slot 3, a leaf).
    fn caller_proved() -> verify_so::Proved {
        verify_so::Proved {
            text: [
                ins(0xb7, 1, 0, 1),    // 0: f: r1 = 1
                ins(0x85, 0x10, 0, 1), // 1: call g (slot 3)
                EXIT,                  // 2
                ins(0xb7, 0, 0, 7),    // 3: g: r0 = 7
                EXIT,
            ]
            .concat(),
            so_sha256: String::new(),
            entries: vec![("f".into(), 0), ("g".into(), 3)],
        }
    }

    #[test]
    fn substitutions_follow_the_callees() {
        let p = caller_proved();
        // A program with g first, then f (its call reaching g): the proved code.
        let prog = [
            ins(0xb7, 0, 0, 7), // 0: g
            EXIT,
            ins(0xb7, 1, 0, 1),     // 2: f
            ins(0x85, 0x10, 0, -4), // 3: call g (slot 0)
            EXIT,
        ]
        .concat();
        assert!(substitutions(&p, &prog, "f", 2, false).unwrap().is_empty());
        // g returns 8: f's own code is the proved one, its callee's is not.
        let mut g8 = prog.clone();
        g8[4] = 8;
        assert_eq!(
            substitutions(&p, &g8, "f", 2, false).unwrap(),
            BTreeMap::from([("g".to_string(), 0)])
        );
        // f calls one slot later: the proof's call site is not there.
        let moved = [
            ins(0xb7, 0, 0, 7),
            EXIT,
            ins(0xb7, 1, 0, 1),
            ins(0xb7, 1, 0, 1),
            ins(0x85, 0x10, 0, -5),
            EXIT,
        ]
        .concat();
        assert!(substitutions(&p, &moved, "f", 2, false)
            .unwrap_err()
            .contains("offsets [2]"));
    }

    #[test]
    fn rerun_needs_the_loops_where_the_proof_cuts() {
        // Proved: g at 3 is loop-free. A copy of g that loops is not re-run.
        let p = caller_proved();
        let looping = [ins(0x07, 0, 0, 1), ins(0x55, 0, -2, 5), EXIT].concat();
        let e = rerun_gate(&p, &looping, &BTreeMap::from([("g".to_string(), 0)])).unwrap_err();
        assert!(e.contains("loops (back edges at offsets {(1, 0)})") && e.contains("has none"));
        let flat = [ins(0xb7, 0, 0, 8), EXIT].concat();
        assert!(rerun_gate(&p, &flat, &BTreeMap::from([("g".to_string(), 0)])).is_ok());
    }

    fn index(mods: &[(&str, &str)]) -> lean_tree::Index {
        lean_tree::Index {
            mods: mods
                .iter()
                .map(|(n, src)| {
                    (
                        n.to_string(),
                        lean_tree::Module {
                            imports: lean_tree::imports(src),
                            src: src.to_string(),
                        },
                    )
                })
                .collect(),
        }
    }

    #[test]
    fn correct_at_arguments() {
        let idx = index(&[
            (
                "Builtins.F.General",
                "import X\n\nnamespace Builtins.F\n\ndef fSem : SemSpec := s\n\n\
                 theorem f_correct_at (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.f)\n    \
                 (hc : CallsTo p (e + 1) e') (ha : Contains p e' Generated.Code.g) :\n    \
                 Correct p e fSem :=\n  sorry\n\nend Builtins.F\n",
            ),
            (
                "Builtins.P.General",
                "namespace Builtins.P\n\ndef pSites : List Nat := [1, 3]\n\ndef pSem : SemSpec := s\n\n\
                 theorem p_correct_at (p : Program) (e em : Nat) (h : Contains p e Generated.Code.p)\n    \
                 (hm : Contains p em Generated.Code.g) (hcm : ∀ k ∈ pSites, CallsTo p (e + k) em) :\n    \
                 Correct p e pSem :=\n  sorry\n\nend Builtins.P\n",
            ),
        ]);
        let ca = lean_tree::find_correct_at(&idx, "f").unwrap();
        assert_eq!(ca.module, "Builtins.F.General");
        assert_eq!(ca.theorem, "Builtins.F.f_correct_at");
        assert_eq!(ca.sem, "Builtins.F.fSem");
        // The program: f at 2 (its call at 2 + 1 reaching slot 0).
        let prog = [
            ins(0xb7, 0, 0, 7),
            EXIT,
            ins(0xb7, 1, 0, 1),
            ins(0x85, 0x10, 0, -4),
            EXIT,
        ]
        .concat();
        let (facts, args) = correct_at_args(&idx, &ca, &prog, 2, "Q.program").unwrap();
        assert_eq!(
            args,
            [
                "Q.program",
                "entry",
                "0",
                "contains_f",
                "calls_1",
                "contains_g"
            ]
        );
        assert!(facts[0]
            .contains("theorem contains_f : Contains Q.program entry Builtins.Generated.Code.f"));
        assert!(facts[1].contains("theorem calls_1 : CallsTo Q.program (entry + 1) 0"));
        assert!(facts[2]
            .contains("theorem contains_g : Contains Q.program 0 Builtins.Generated.Code.g"));
        let m = correct_module(
            "Q",
            "F2",
            "Builtins.F.General",
            &ca,
            &facts,
            &args,
            2,
            "About.",
            "q.so",
        );
        assert!(m.starts_with("import Builtins.F.General\nimport Q.Program\n"));
        assert!(m.contains("instance : TextView Q.program.text"));
        assert!(m.contains(
            "theorem correct : Correct Q.program entry Builtins.F.fSem :=\n  \
             Builtins.F.f_correct_at Q.program entry 0 contains_f calls_1 contains_g\n"
        ));
        assert!(m.ends_with("#print axioms Q.F2.correct\n"));
        // A list of call sites: the slot from its first, each one decided.
        let ca = lean_tree::find_correct_at(&idx, "p").unwrap();
        let prog = [
            ins(0xb7, 0, 0, 7),     // 0: g
            EXIT,                   // 1
            ins(0xb7, 1, 0, 1),     // 2: p
            ins(0x85, 0x10, 0, -4), // 3: call g (p + 1)
            ins(0xb7, 1, 0, 1),     // 4
            ins(0x85, 0x10, 0, -6), // 5: call g (p + 3)
            EXIT,
        ]
        .concat();
        let (facts, args) = correct_at_args(&idx, &ca, &prog, 2, "Q.program").unwrap();
        assert_eq!(
            args,
            [
                "Q.program",
                "entry",
                "0",
                "contains_p",
                "contains_g",
                "calls_pSites"
            ]
        );
        assert!(facts[2].contains("∀ k ∈ Builtins.P.pSites, CallsTo Q.program (entry + k) 0"));
        assert!(facts[2].contains("rcases hk with rfl | rfl <;>"));
        // No call where the theorem says: no argument.
        let flat = [ins(0xb7, 0, 0, 7), EXIT, ins(0xb7, 1, 0, 1), EXIT].concat();
        assert!(correct_at_args(&idx, &ca, &flat, 2, "Q.program")
            .unwrap_err()
            .contains("no call"));
    }
}
