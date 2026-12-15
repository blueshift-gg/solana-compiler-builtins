//! `xtask verify-so`: are the libcalls in a program's `.so` the proved bytes?
//!
//! The proofs are about the harness `.so` (`lean/Builtins/Generated`): each
//! theorem runs its builtin from its entry slot there. A program that depends
//! on this crate compiles the libcalls itself, with its own LTO, so its copies
//! are proved only if they are the same bytes. This check finds each libcall's
//! proved body in an arbitrary sBPF v3 `.so` and reports it as
//!
//! - **proved**: a function of the program is, slot for slot, the proved body
//!   (below), and every internal `call` in it lands on a function that is in
//!   turn the proved callee;
//! - **absent**: no function of the program is, or resembles, the body (not
//!   linked, or inlined beyond recognition: see "Limits");
//! - **different** (a failure): a function of the program that is not a proved
//!   body is this libcall's body calling other callees, or resembles it (see
//!   [`SIMILAR`]): most likely the libcall compiled differently, whose bytes no
//!   theorem covers.
//!
//! That is the best-effort mode, for a bare `.so`. With the program's assembly
//! listing (`--asm`, [`crate::listing`]), [`check_named`] looks each libcall up
//! by name instead: every function named by its symbol (or an alias, or a clone
//! such as `memcpy.specialized.1`) is proved or different, whatever it looks
//! like, with the non-libcall functions it calls named; absent means no
//! function has the name. The rest of this comment is about matching a body,
//! which both modes share, and the best-effort search.
//!
//! # Matching
//!
//! The `.so`s `sbpf-linker` 0.2.8 writes have no section headers, so no
//! symbol table; with `--btf` and `-C debuginfo` they keep DWARF, but its
//! addresses are those of the object before `sbpf-linker` re-assembled it, not
//! of the output. So functions are found from the code itself: the *function
//! starts* of a program are its entry, the target of every internal `call`
//! (`pc + 1 + imm`) and every `lddw` constant that is a slot address in the text
//! (the `callx` targets). A function's *body* is [`extract::body`]: the slots
//! reachable from its start without following calls.
//!
//! The proved body of a libcall is its body in the proved text from its entry
//! (`Program.lean`, `Entries.lean`). A program function at `p` *is* the proved
//! function at `e` when the two bodies are the same offsets holding the same
//! bytes, except that an internal `call`'s `imm` is not compared (calls are
//! pc-relative, so it depends on where the callee was placed); instead the
//! program's call must land on a function that is in turn the proved callee,
//! recursively (`__subdf3` calls `__adddf3`). Jumps are pc-relative, so equal
//! bytes at equal offsets execute the same instructions. Syscalls are compared
//! as bytes (their `imm` is the syscall's hash).
//!
//! # What a match does and does not give
//!
//! A theorem states what running its builtin's entry in the harness program
//! does. A matched copy runs the same instructions on the same registers and
//! memory, calls equal callees and never reads its own code, so the theorem
//! carries over; that step is this argument, not a Lean proof. It assumes the
//! program runs on the same sBPF version (v3, checked) and that the caller
//! meets the theorem's precondition (the C ABI: arguments in `r1`-`r5`, stack
//! frame), as compiled Rust does.
//!
//! # Limits
//!
//! - A libcall inlined into its caller leaves no function to find. The
//!   exports carry `#[inline(never)]` (`libcall-check` requires it), so LLVM
//!   does not inline them; a call the backend emits itself (`__udivti3` for
//!   `u128 / u128`, `memcpy` for a large copy) is never inlined. Inlined copies
//!   of the memory functions usually still contain their syscall: a
//!   `sol_memcpy_`, `sol_memmove_`, `sol_memset_` or `sol_memcmp_` outside every
//!   proved body is reported as a warning (the program may call the syscall
//!   itself).
//! - "Different" is certain for a function that is a proved body but for its
//!   callees; otherwise it is a similarity heuristic ([`SIMILAR`]): a recompiled
//!   libcall changed beyond it, or one of fewer than [`MIN_SIMILAR_LEN`] slots,
//!   shows as absent. A program's own function can, in principle, resemble a
//!   libcall.
//! - Identical bodies (`__gedf2` and `__gtdf2`; `__ledf2`, `__ltdf2`, `__eqdf2`
//!   and `__nedf2`; `memcmp` and `bcmp`) cannot be told apart: one function
//!   matches all of them, and each theorem covers it.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use sbpf_lean_conformance::{difftest::hexser, elf, generate};

use crate::{
    extract::{self, body},
    listing::{self, Layout, Listing},
};

/// A function that is not a proved body is reported as a different copy of a
/// libcall when the longest common subsequence of their opcodes (in slot order)
/// covers at least this share of the longer one. Calibration: `bcmp` recompiled
/// in a program (other registers, a rotated loop, 78 slots for 83) is 0.89 alike;
/// the harness's own functions are at most 0.63 alike to any libcall (its
/// `fixed::<N>` wrappers, `memcmp` inlined at a constant length).
pub const SIMILAR: f64 = 0.75;
/// Libcall bodies shorter than this many slots are not compared by similarity.
pub const MIN_SIMILAR_LEN: usize = 8;

/// The memory builtins, exported without the `__` prefix.
const MEM: [&str; 5] = ["bcmp", "memcmp", "memcpy", "memmove", "memset"];

/// The libm builtins, exported under their C names (no `__` prefix).
const LIBM: [&str; 28] = [
    "cbrt",
    "cbrtf",
    "ceil",
    "ceilf",
    "fdim",
    "fdimf",
    "floor",
    "floorf",
    "fma",
    "fmaf",
    "fmaximum",
    "fmaximum_num",
    "fmaximum_numf",
    "fmaximumf",
    "fminimum",
    "fminimum_num",
    "fminimum_numf",
    "fminimumf",
    "fmod",
    "fmodf",
    "rint",
    "rintf",
    "round",
    "roundf",
    "sqrt",
    "sqrtf",
    "trunc",
    "truncf",
];

/// The exported symbol of registry builtin `name`.
pub fn symbol(name: &str) -> String {
    if MEM.contains(&name) || LIBM.contains(&name) {
        name.to_string()
    } else {
        format!("__{name}")
    }
}

fn slot(text: &[u8], pc: u64) -> [u8; 8] {
    text.get(8 * pc as usize..8 * pc as usize + 8)
        .map(|s| s.try_into().unwrap())
        .unwrap_or([0; 8])
}

fn imm(i: [u8; 8]) -> i32 {
    i32::from_le_bytes(i[4..8].try_into().unwrap())
}

fn is_internal_call(i: [u8; 8]) -> bool {
    i[0] == 0x85 && i[1] >> 4 == 1
}

fn is_syscall(i: [u8; 8]) -> bool {
    i[0] == 0x85 && i[1] >> 4 == 0
}

/// The target slot of the internal call at `pc`, if it is inside the text.
fn call_target(text: &[u8], pc: u64) -> Option<u64> {
    let t = pc as i64 + 1 + imm(slot(text, pc)) as i64;
    u64::try_from(t)
        .ok()
        .filter(|&t| t < (text.len() / 8) as u64)
}

/// The proved text and each builtin's entry.
pub struct Proved {
    pub text: Vec<u8>,
    pub so_sha256: String,
    /// (registry name, entry slot), in registry order.
    pub entries: Vec<(String, u64)>,
}

/// The text of `Program.lean` (the inverse of [`extract::program_lean`]) and its
/// `soSha256`.
pub fn parse_program_lean(s: &str) -> Result<(Vec<u8>, String), String> {
    let after = |key: &str| {
        s.split_once(key)
            .map(|(_, r)| r.trim_start())
            .ok_or(format!("Program.lean: no `{key}`"))
    };
    let size: usize = after("def textSize : Nat :=")?
        .split_whitespace()
        .next()
        .and_then(|n| n.parse().ok())
        .ok_or("Program.lean: bad textSize")?;
    let sha = after("def soSha256 : String :=")?
        .trim_start_matches('"')
        .split('"')
        .next()
        .unwrap_or_default()
        .to_string();
    let chunks = after("def chunks : Array Nat := #[")?
        .split(']')
        .next()
        .unwrap_or_default();
    let mut text = Vec::with_capacity(size);
    for c in chunks.split(',') {
        let hex = c
            .trim()
            .strip_prefix("0x")
            .ok_or_else(|| format!("Program.lean: bad chunk {:?}", c.trim()))?;
        let len = (size - text.len()).min(extract::CHUNK);
        let mut be = hex.to_string();
        if be.len() % 2 == 1 {
            be.insert(0, '0');
        }
        let mut b = hexser::decode(&be)?;
        b.reverse();
        if b.len() > len {
            return Err("Program.lean: a chunk is longer than its share of textSize".into());
        }
        b.resize(len, 0);
        text.extend(b);
    }
    if text.len() != size || !size.is_multiple_of(8) {
        return Err(format!(
            "Program.lean: the chunks hold {} bytes, textSize is {size}",
            text.len()
        ));
    }
    Ok((text, sha))
}

/// The `| "name" => some slot` arms of `Entries.lean`.
pub fn parse_entries_lean(s: &str) -> Vec<(String, u64)> {
    s.lines()
        .filter_map(|l| {
            let rest = l.trim_start().strip_prefix("| \"")?;
            let (name, rest) = rest.split_once('"')?;
            let n = rest.trim_start().strip_prefix("=> some ")?;
            let n: String = n.chars().take_while(char::is_ascii_digit).collect();
            Some((name.to_string(), n.parse().ok()?))
        })
        .collect()
}

pub fn load_proved(dir: &Path) -> Result<Proved, String> {
    let read = |f: &str| {
        let p = dir.join(f);
        std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))
    };
    let (text, so_sha256) = parse_program_lean(&read("Program.lean")?)?;
    let entries = parse_entries_lean(&read("Entries.lean")?);
    if entries.is_empty() {
        return Err("Entries.lean: no entries".into());
    }
    Ok(Proved {
        text,
        so_sha256,
        entries,
    })
}

/// The function starts of a program (module doc): its entry, every internal
/// call target and every `lddw` constant that is the address of a slot of the
/// text, excluding second slots of an `lddw`.
pub fn function_starts(text: &[u8], vaddr: u64, entry: u64) -> BTreeSet<u64> {
    let tails = extract::lddw_tails(text);
    let n = tails.len() as u64;
    let mut out = BTreeSet::from([entry]);
    for pc in 0..n {
        if tails[pc as usize] {
            continue;
        }
        let i = slot(text, pc);
        if is_internal_call(i) {
            out.extend(call_target(text, pc));
        } else if i[0] == 0x18 {
            let a = (imm(slot(text, pc + 1)) as u32 as u64) << 32 | imm(i) as u32 as u64;
            if a >= vaddr && (a - vaddr).is_multiple_of(8) && (a - vaddr) / 8 < n {
                out.insert((a - vaddr) / 8);
            }
        }
    }
    out.retain(|&s| s < n && !tails[s as usize]);
    out
}

/// Compares program functions with proved ones.
pub struct Matcher<'a> {
    pub proved: &'a [u8],
    pub prog: &'a [u8],
    /// Pairs being compared (a call cycle is assumed to match: the bodies are
    /// compared slot by slot, so a cycle of equal bodies runs equally).
    open: BTreeSet<(u64, u64)>,
}

impl<'a> Matcher<'a> {
    pub fn new(proved: &'a [u8], prog: &'a [u8]) -> Self {
        Matcher {
            proved,
            prog,
            open: BTreeSet::new(),
        }
    }

    /// Whether the program function at `p` is the proved function at `e`
    /// (module doc), with the first difference otherwise.
    pub fn same(&mut self, e: u64, p: u64) -> Result<(), String> {
        if !self.open.insert((e, p)) {
            return Ok(());
        }
        let r = self.same_inner(e, p);
        self.open.remove(&(e, p));
        r
    }

    fn same_inner(&mut self, e: u64, p: u64) -> Result<(), String> {
        for o in self.same_body(e, p)? {
            let he = call_target(self.proved, e + o).ok_or("a proved call leaves the text")?;
            let pe = call_target(self.prog, p + o)
                .ok_or_else(|| format!("+{o}: the call leaves the text"))?;
            self.same(he, pe)
                .map_err(|m| format!("+{o}: the callee at slot {pe} differs ({m})"))?;
        }
        Ok(())
    }

    /// Whether the bodies at `e` and `p` hold the same bytes at the same offsets,
    /// calls' `imm` aside; the offsets of the internal calls if so.
    pub fn same_body(&self, e: u64, p: u64) -> Result<Vec<u64>, String> {
        let b = body(self.proved, e).ok_or("the proved body leaves the text")?;
        let n = (self.prog.len() / 8) as u64;
        let mut calls = Vec::new();
        for &pc in &b {
            let o = pc - e;
            if p + o >= n {
                return Err(format!("+{o} is past the end of the text"));
            }
            let (h, q) = (slot(self.proved, pc), slot(self.prog, p + o));
            if is_internal_call(h) {
                if h[..4] != q[..4] {
                    return Err(format!("+{o}: not the same call"));
                }
                calls.push(o);
            } else if h != q {
                return Err(format!("+{o}: {} instead of {}", hex8(q), hex8(h)));
            }
        }
        Ok(calls)
    }
}

fn hex8(i: [u8; 8]) -> String {
    i.iter().map(|b| format!("{b:02x}")).collect()
}

/// The opcode of each slot of a body, in slot order (registers are left out: a
/// recompiled copy is usually allocated differently).
fn shape(text: &[u8], b: &BTreeSet<u64>) -> Vec<u8> {
    b.iter().map(|&pc| slot(text, pc)[0]).collect()
}

/// The longest common subsequence of `a` and `b` over the longer length.
pub fn similarity(a: &[u8], b: &[u8]) -> f64 {
    let m = a.len().max(b.len());
    if m == 0 {
        return 1.0;
    }
    let mut prev = vec![0u16; b.len() + 1];
    let mut cur = vec![0u16; b.len() + 1];
    for &x in a {
        for (j, &y) in b.iter().enumerate() {
            cur[j + 1] = if x == y {
                prev[j] + 1
            } else {
                prev[j + 1].max(cur[j])
            };
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()] as f64 / m as f64
}

/// What became of one libcall.
#[derive(Debug, PartialEq)]
pub enum Status {
    /// The program functions that are its proved body.
    Proved(Vec<u64>),
    Absent,
    /// Functions that resemble it, with their similarity, and the proved copies
    /// found besides (possibly none).
    Different(Vec<(u64, f64)>, Vec<u64>),
}

pub struct Report {
    pub rows: Vec<(String, Status)>,
    /// Memory syscalls outside every proved body: (slot, syscall name).
    pub stray_syscalls: Vec<(u64, &'static str)>,
    pub functions: usize,
}

const MEM_SYSCALLS: [(u32, &str); 4] = [
    (generate::SYS_MEMCPY, "sol_memcpy_"),
    (generate::SYS_MEMMOVE, "sol_memmove_"),
    (generate::SYS_MEMSET, "sol_memset_"),
    (generate::SYS_MEMCMP, "sol_memcmp_"),
];

/// Check the program text `prog` (at `vaddr`, entry slot `entry`) against `p`.
pub fn check(p: &Proved, prog: &[u8], vaddr: u64, entry: u64) -> Report {
    let starts = function_starts(prog, vaddr, entry);
    let mut m = Matcher::new(&p.text, prog);
    let mut found: BTreeMap<&str, Vec<u64>> = BTreeMap::new();
    // Program slots covered by a proved function (with its callees).
    let mut covered = BTreeSet::new();
    let mut matched = BTreeSet::new();
    for (name, e) in &p.entries {
        for &s in &starts {
            if m.same(*e, s).is_ok() {
                found.entry(name).or_default().push(s);
                matched.insert(s);
                cover(prog, s, &mut covered);
            }
        }
    }
    // Every other function against every libcall: the same body with other
    // callees, or (for bodies of at least MIN_SIMILAR_LEN slots) a similar one.
    let mut near: BTreeMap<&str, Vec<(u64, f64)>> = BTreeMap::new();
    let proved_shapes: Vec<(&str, u64, Vec<u8>)> = p
        .entries
        .iter()
        .filter_map(|(n, e)| Some((n.as_str(), *e, shape(&p.text, &body(&p.text, *e)?))))
        .collect();
    for &s in starts.iter().filter(|s| !matched.contains(s)) {
        let Some(b) = body(prog, s) else { continue };
        let sh = shape(prog, &b);
        let alike: Vec<(&str, f64)> = proved_shapes
            .iter()
            .filter_map(|(n, e, ps)| {
                if m.same_body(*e, s).is_ok() {
                    return Some((*n, 1.0));
                }
                let comparable = ps.len() >= MIN_SIMILAR_LEN
                    && 2 * sh.len() >= ps.len()
                    && sh.len() <= 2 * ps.len();
                let r = if comparable { similarity(ps, &sh) } else { 0.0 };
                (r >= SIMILAR).then_some((*n, r))
            })
            .collect();
        // The most alike libcalls (several when their bodies are identical).
        let best = alike.iter().map(|a| a.1).fold(0.0, f64::max);
        for (n, r) in alike.into_iter().filter(|a| a.1 == best) {
            near.entry(n).or_default().push((s, r));
        }
    }
    let rows = p
        .entries
        .iter()
        .map(|(n, _)| {
            let f = found.remove(n.as_str()).unwrap_or_default();
            let st = match near.remove(n.as_str()) {
                Some(d) => Status::Different(d, f),
                None if f.is_empty() => Status::Absent,
                None => Status::Proved(f),
            };
            (n.clone(), st)
        })
        .collect();
    let tails = extract::lddw_tails(prog);
    let stray_syscalls = (0..tails.len() as u64)
        .filter(|&pc| !tails[pc as usize] && !covered.contains(&pc))
        .filter_map(|pc| {
            let i = slot(prog, pc);
            let name = MEM_SYSCALLS
                .iter()
                .find(|(h, _)| is_syscall(i) && imm(i) as u32 == *h)?
                .1;
            Some((pc, name))
        })
        .collect();
    Report {
        rows,
        stray_syscalls,
        functions: starts.len(),
    }
}

/// One function of the program that is a libcall by its name in the listing:
/// the libcall's symbol, an alias of it, or a clone LLVM made of it
/// (`memcpy.specialized.1`).
#[derive(Debug, PartialEq)]
pub struct NamedCopy {
    pub function: String,
    pub at: u64,
    /// Why it is not the proved body ([`Matcher::same`]), `None` if it is.
    pub diff: Option<String>,
    /// The functions its body calls that are not libcalls (outlined helpers,
    /// a shared comparison): named so a different copy says what it runs.
    pub helpers: Vec<String>,
}

/// What became of one libcall, by name (`--asm`).
#[derive(Debug, PartialEq)]
pub enum Named {
    /// Every copy is the proved body (callees included).
    Proved(Vec<NamedCopy>),
    /// Some copy is not (a failure); all copies, proved ones included.
    Different(Vec<NamedCopy>),
    /// No function of the `.so` has the name; `true` if the listing defines it
    /// but the entry does not reach it (`sbpf-linker` dropped it).
    Absent(bool),
}

pub struct NamedReport {
    pub rows: Vec<(String, Named)>,
    /// Memory syscalls outside every libcall copy: (slot, syscall, function).
    pub stray_syscalls: Vec<(u64, &'static str, String)>,
    pub functions: usize,
}

/// Whether listing function `f` is a copy of the libcall with symbol `sym`.
pub fn names_libcall(f: &str, sym: &str) -> bool {
    f == sym || f.strip_prefix(sym).is_some_and(|r| r.starts_with('.'))
}

/// The internal call targets of the body at `s`.
fn callees(text: &[u8], s: u64) -> BTreeSet<u64> {
    body(text, s)
        .unwrap_or_default()
        .into_iter()
        .filter(|&pc| is_internal_call(slot(text, pc)))
        .filter_map(|pc| call_target(text, pc))
        .collect()
}

/// Check the program text `prog` against `p`, naming functions by the listing
/// `l` placed by `lay` ([`listing::layout`], which checked it against `prog`).
/// Exact: each libcall is looked up by name, so a copy is proved or different
/// whatever it looks like, and absent only when no function has its name.
pub fn check_named(p: &Proved, prog: &[u8], l: &Listing, lay: &Layout) -> NamedReport {
    let syms: BTreeSet<String> = p.entries.iter().map(|(n, _)| symbol(n)).collect();
    let mut covered = BTreeSet::new();
    let mut rows = Vec::new();
    for (n, e) in &p.entries {
        let sym = symbol(n);
        let mut copies = Vec::new();
        for (f, &at) in &lay.start {
            if !names_libcall(f, &sym) {
                continue;
            }
            let diff = Matcher::new(&p.text, prog).same(*e, at).err();
            let helpers = callees(prog, at)
                .into_iter()
                .map(|c| lay.name_at(l, c).unwrap_or("?").to_string())
                .filter(|c| !syms.iter().any(|s| names_libcall(c, s)))
                .collect();
            cover(prog, at, &mut covered);
            copies.push(NamedCopy {
                function: f.clone(),
                at,
                diff,
                helpers,
            });
        }
        let st = if copies.is_empty() {
            Named::Absent(lay.dropped.iter().any(|f| names_libcall(f, &sym)))
        } else if copies.iter().all(|c| c.diff.is_none()) {
            Named::Proved(copies)
        } else {
            Named::Different(copies)
        };
        rows.push((n.clone(), st));
    }
    let tails = extract::lddw_tails(prog);
    let stray_syscalls = (0..tails.len() as u64)
        .filter(|&pc| !tails[pc as usize] && !covered.contains(&pc))
        .filter_map(|pc| {
            let i = slot(prog, pc);
            let name = MEM_SYSCALLS
                .iter()
                .find(|(h, _)| is_syscall(i) && imm(i) as u32 == *h)?
                .1;
            let f = lay
                .placed
                .iter()
                .filter(|q| q.1 <= pc)
                .max_by_key(|q| q.1)
                .map_or("?".to_string(), |q| l.funcs[q.0].names[0].clone());
            Some((pc, name, f))
        })
        .collect();
    NamedReport {
        rows,
        stray_syscalls,
        functions: lay.placed.len(),
    }
}

/// Read the listing at `asm` and place it in the program ([`listing::layout`]).
pub fn load_listing(
    asm: &Path,
    text: &[u8],
    vaddr: u64,
    entry: u64,
) -> Result<(Listing, Layout), String> {
    let src = std::fs::read_to_string(asm).map_err(|e| format!("{}: {e}", asm.display()))?;
    let l = listing::parse(&src).map_err(|e| format!("{}: {e}", asm.display()))?;
    let lay =
        listing::layout(&l, text, vaddr, entry).map_err(|e| format!("{}: {e}", asm.display()))?;
    Ok((l, lay))
}

/// Print the exact report; whether it passed.
fn print_named(p: &Proved, r: &NamedReport, require_all: bool) -> bool {
    let entry_of: BTreeMap<&str, u64> = p.entries.iter().map(|(n, e)| (n.as_str(), *e)).collect();
    let mut ok = true;
    for (n, st) in &r.rows {
        let len = body(&p.text, entry_of[n.as_str()]).map_or(0, |b| b.len());
        let sym = symbol(n);
        match st {
            Named::Proved(cs) => {
                let at: Vec<String> = cs
                    .iter()
                    .map(|c| {
                        if c.function == sym {
                            format!("{}", c.at)
                        } else {
                            format!("{} ({})", c.at, c.function)
                        }
                    })
                    .collect();
                println!(
                    "  {sym:<14} proved     at slot {} ({len} slots)",
                    at.join(", ")
                )
            }
            Named::Absent(dropped) => {
                let why = if *dropped {
                    "     (defined, not reached from the entry: not in the .so)"
                } else {
                    ""
                };
                if require_all {
                    ok = false;
                    println!("  {sym:<14} ABSENT     (every libcall is required here){why}")
                } else {
                    println!("  {sym:<14} absent{why}")
                }
            }
            Named::Different(cs) => {
                ok = false;
                println!("  {sym:<14} DIFFERENT  not the proved body ({len} slots): unproved");
                for c in cs {
                    let h = if c.helpers.is_empty() {
                        String::new()
                    } else {
                        format!("; calls {}", c.helpers.join(", "))
                    };
                    match &c.diff {
                        None => println!("    {} at slot {}: proved{h}", c.function, c.at),
                        Some(d) => println!(
                            "    {} at slot {}: first difference {d}{h}",
                            c.function, c.at
                        ),
                    }
                }
            }
        }
    }
    for (pc, name, f) in &r.stray_syscalls {
        println!(
            "warning: {name} at slot {pc} in {f}, outside every libcall: an inlined (unproved) copy of a memory libcall, or the program's own syscall"
        );
    }
    let count = |f: fn(&Named) -> bool| r.rows.iter().filter(|(_, s)| f(s)).count();
    println!(
        "exact (by name): {} proved, {} absent, {} different",
        count(|s| matches!(s, Named::Proved(_))),
        count(|s| matches!(s, Named::Absent(_))),
        count(|s| matches!(s, Named::Different(_)))
    );
    ok
}

/// Add the body of the function at `s` and of its callees to `out`.
fn cover(text: &[u8], s: u64, out: &mut BTreeSet<u64>) {
    let mut todo = vec![s];
    let mut seen = BTreeSet::new();
    while let Some(s) = todo.pop() {
        if !seen.insert(s) {
            continue;
        }
        for pc in body(text, s).unwrap_or_default() {
            out.insert(pc);
            if is_internal_call(slot(text, pc)) {
                todo.extend(call_target(text, pc));
            }
        }
    }
}

/// `xtask verify-so`; whether it passed (`Err`: it could not run).
///
/// With `lean = Some((file, ns))`, it also writes the program's text as a Lean
/// `Program` in namespace `ns` ([`extract::program_lean_in`]), to run or prove the
/// program's own copies of the libcalls (`lake exe spec-check --program`).
pub fn main(
    so: &Path,
    asm: Option<&Path>,
    proved_dir: &Path,
    require_all: bool,
    lean: Option<(&Path, &str)>,
) -> Result<bool, String> {
    let p = load_proved(proved_dir)?;
    let bytes = std::fs::read(so).map_err(|e| format!("{}: {e}", so.display()))?;
    if bytes.len() < 52 || u32::from_le_bytes(bytes[48..52].try_into().unwrap()) != 3 {
        return Err(format!(
            "{}: not an sBPF v3 ELF (e_flags must be 3)",
            so.display()
        ));
    }
    let elf = elf::parse(&bytes)?;
    if let Some((file, ns)) = lean {
        let header = format!(
            "/-! Generated by `xtask verify-so --lean` (xtask/src/verify_so.rs) from\n`{}`. Do not edit. -/",
            so.file_name().map_or(String::new(), |n| n.to_string_lossy().into_owned())
        );
        let src = extract::program_lean_in(&bytes, &elf.text, elf.vaddr, &header, ns);
        std::fs::write(file, src).map_err(|e| format!("{}: {e}", file.display()))?;
    }
    if let Some(asm) = asm {
        let (l, lay) = load_listing(asm, &elf.text, elf.vaddr, elf.entry)?;
        let r = check_named(&p, &elf.text, &l, &lay);
        println!(
            "{}: text {} slots at {:#x}, {} functions named by {} (checked against the .so)",
            so.display(),
            elf.text.len() / 8,
            elf.vaddr,
            r.functions,
            asm.display()
        );
        println!(
            "proved bodies: {} (harness .so sha256 {})",
            proved_dir.display(),
            p.so_sha256
        );
        return Ok(print_named(&p, &r, require_all));
    }
    let r = check(&p, &elf.text, elf.vaddr, elf.entry);
    println!(
        "{}: text {} slots at {:#x}, {} functions (entry, call and lddw targets)",
        so.display(),
        elf.text.len() / 8,
        elf.vaddr,
        r.functions
    );
    println!(
        "proved bodies: {} (harness .so sha256 {})",
        proved_dir.display(),
        p.so_sha256
    );
    println!(
        "BEST EFFORT (no --asm): libcalls found by likeness to the proved bodies; \"absent\" may be a \
         copy changed beyond recognition. Pass the linker's listing (--asm) for an exact check."
    );
    let entry_of: BTreeMap<&str, u64> = p.entries.iter().map(|(n, e)| (n.as_str(), *e)).collect();
    let mut ok = true;
    for (n, st) in &r.rows {
        let len = body(&p.text, entry_of[n.as_str()]).map_or(0, |b| b.len());
        let sym = symbol(n);
        match st {
            Status::Proved(at) => {
                println!("  {sym:<14} proved     at slot {at:?} ({len} slots)")
            }
            Status::Absent if require_all => {
                ok = false;
                println!("  {sym:<14} ABSENT     (every libcall is required here)")
            }
            Status::Absent => println!("  {sym:<14} absent"),
            Status::Different(d, f) => {
                ok = false;
                let d: Vec<String> = d
                    .iter()
                    .map(|(s, r)| format!("slot {s} ({:.0}% alike)", 100.0 * r))
                    .collect();
                println!(
                    "  {sym:<14} DIFFERENT  {} resembles the proved body ({len} slots) but is not it: unproved{}",
                    d.join(", "),
                    if f.is_empty() {
                        String::new()
                    } else {
                        format!("; proved copies at slot {f:?}")
                    }
                );
                for (s, _) in d_slots(st) {
                    if let Err(e) = Matcher::new(&p.text, &elf.text).same(entry_of[n.as_str()], s) {
                        println!("    slot {s}: first difference {e}");
                    }
                }
            }
        }
    }
    for (pc, name) in &r.stray_syscalls {
        println!(
            "warning: {name} at slot {pc}, outside every proved body: an inlined (unproved) copy of a memory libcall, or the program's own syscall"
        );
    }
    let count = |f: fn(&Status) -> bool| r.rows.iter().filter(|(_, s)| f(s)).count();
    println!(
        "best effort: {} proved, {} absent (or missed), {} different",
        count(|s| matches!(s, Status::Proved(_))),
        count(|s| matches!(s, Status::Absent)),
        count(|s| matches!(s, Status::Different(..)))
    );
    Ok(ok)
}

fn d_slots(st: &Status) -> Vec<(u64, f64)> {
    match st {
        Status::Different(d, _) => d.clone(),
        _ => Vec::new(),
    }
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

    fn text(slots: &[[u8; 8]]) -> Vec<u8> {
        slots.concat()
    }

    /// slot 0: `f` = call g; exit. slot 2: `g` = mov r0, 7; exit.
    fn proved() -> Proved {
        let t = text(&[ins(0x85, 0x10, 0, 1), EXIT, ins(0xb7, 0, 0, 7), EXIT]);
        Proved {
            text: t,
            so_sha256: String::new(),
            entries: vec![("f".into(), 0), ("g".into(), 2)],
        }
    }

    #[test]
    fn program_lean_round_trip() {
        let t: Vec<u8> = (0..2056u32).map(|k| (k * 7 % 251) as u8).collect();
        let mut t = t;
        t[2048..].fill(0); // a last chunk of zeros
        t[1023] = 0; // a chunk whose top byte is zero
        let s = extract::program_lean_of(b"so", &t, 0x1_0000_0000);
        assert_eq!(parse_program_lean(&s).unwrap().0, t);
    }

    #[test]
    fn program_lean_in_namespace() {
        let t = text(&[ins(0xb7, 0, 0, 7), EXIT]);
        let s = extract::program_lean_in(b"so", &t, 0x1_0000_0000, "/-! h -/", "A.B");
        assert!(s.contains("\nnamespace A.B\n") && s.ends_with("end A.B\n"));
        assert!(s.contains("The program as the model runs it"));
        assert!(!s.contains("Builtins.Generated"));
        assert_eq!(parse_program_lean(&s).unwrap().0, t);
        let h = extract::program_lean_of(b"so", &t, 0x1_0000_0000);
        assert!(h.contains("The harness program as the model runs it"));
    }

    #[test]
    fn entries_lean_arms() {
        let s = "def entry : String → Option Nat\n  | \"adddf3\" => some 18691  -- call at slot 42\n  | \"bcmp\" => some 7  -- callx at slot 1\n  | _ => none\n";
        assert_eq!(
            parse_entries_lean(s),
            [("adddf3".to_string(), 18691), ("bcmp".to_string(), 7)]
        );
    }

    #[test]
    fn calls_compare_by_callee() {
        let p = proved();
        // Program: entry calls f (slot 3); g is at slot 1, f at 3 calls it.
        let prog = text(&[
            ins(0x85, 0x10, 0, 2), // 0: call f (slot 3)
            ins(0xb7, 0, 0, 7),    // 1: g
            EXIT,
            ins(0x85, 0x10, 0, -3), // 3: f: call g (slot 1)
            EXIT,
        ]);
        let r = check(&p, &prog, 0x1_0000_0000, 0);
        assert_eq!(r.rows[0].1, Status::Proved(vec![3]));
        assert_eq!(r.rows[1].1, Status::Proved(vec![1]));
        // The same f calling a different g: f is not proved.
        let mut bad = prog.clone();
        bad[8 + 4] = 8; // g returns 8
        let r = check(&p, &bad, 0x1_0000_0000, 0);
        assert_eq!(r.rows[0].1, Status::Different(vec![(3, 1.0)], vec![]));
        assert!(Matcher::new(&p.text, &bad).same(0, 3).is_err());
        // A call that leaves the text.
        let mut out = prog.clone();
        out[3 * 8 + 4..3 * 8 + 8].copy_from_slice(&100i32.to_le_bytes());
        assert!(Matcher::new(&p.text, &out).same(0, 3).is_err());
    }

    #[test]
    fn similar_function_is_different() {
        // A 10-slot proved body and a program copy with one slot changed.
        let body: Vec<[u8; 8]> = (0..9)
            .map(|k| ins(0x07, k as u8 % 10, 0, k))
            .chain([EXIT])
            .collect();
        let p = Proved {
            text: text(&body),
            so_sha256: String::new(),
            entries: vec![("h".into(), 0)],
        };
        let mut prog = body.clone();
        prog[4] = ins(0x07, 4, 0, 99);
        let r = check(&p, &text(&prog), 0x1_0000_0000, 0);
        assert!(matches!(&r.rows[0].1, Status::Different(d, f) if d[0].0 == 0 && f.is_empty()));
        let r = check(&p, &text(&body), 0x1_0000_0000, 0);
        assert_eq!(r.rows[0].1, Status::Proved(vec![0]));
        // Unrelated code is absent.
        let other: Vec<[u8; 8]> = (0..9)
            .map(|k| ins(0xbf, k as u8, 0, 0))
            .chain([EXIT])
            .collect();
        let r = check(&p, &text(&other), 0x1_0000_0000, 0);
        assert_eq!(r.rows[0].1, Status::Absent);
    }

    #[test]
    fn lddw_targets_are_starts() {
        // 0: lddw r1, vaddr + 8 * 3; 2: callx r1; 3: exit
        let v = 0x1_0000_0000u64 + 24;
        let t = text(&[
            ins(0x18, 1, 0, v as u32 as i32),
            ins(0, 0, 0, (v >> 32) as i32),
            ins(0x8d, 1, 0, 0),
            EXIT,
        ]);
        assert_eq!(
            function_starts(&t, 0x1_0000_0000, 0),
            BTreeSet::from([0, 3])
        );
    }

    #[test]
    fn stray_memory_syscalls() {
        let p = proved();
        let t = text(&[ins(0x85, 0, 0, generate::SYS_MEMCPY as i32), EXIT]);
        let r = check(&p, &t, 0x1_0000_0000, 0);
        assert_eq!(r.stray_syscalls, [(0, "sol_memcpy_")]);
    }

    /// The program of `named_listing`: entrypoint calls __f (slot 4), which
    /// calls __g (slot 2), which returns `ret`.
    fn named_prog(ret: i32) -> Vec<u8> {
        text(&[
            ins(0x85, 0x10, 0, 3), // 0: call __f
            EXIT,
            ins(0xb7, 0, 0, ret), // 2: __g
            EXIT,
            ins(0x85, 0x10, 0, -3), // 4: __f: call (slot 2)
            EXIT,
        ])
    }

    fn named(asm: &str, prog: &[u8]) -> NamedReport {
        let l = listing::parse(asm).unwrap();
        let lay = listing::layout(&l, prog, 0x1_0000_0000, 0).unwrap();
        check_named(&proved(), prog, &l, &lay)
    }

    const NAMED: &str = "\t.text\nentrypoint:\n\tcall __f\n\texit\n__g:\n\tr0 = 7\n\texit\n__f:\n\tcall __g\n\texit\n";

    /// A row as (status, [(function, slot, proved, helpers)]): the diff
    /// messages are long, so only whether each copy differs.
    type Verdict = (&'static str, Vec<(String, u64, bool, Vec<String>)>);

    fn verdict(st: &Named) -> Verdict {
        let cs = |cs: &Vec<NamedCopy>| {
            cs.iter()
                .map(|c| {
                    (
                        c.function.clone(),
                        c.at,
                        c.diff.is_none(),
                        c.helpers.clone(),
                    )
                })
                .collect()
        };
        match st {
            Named::Proved(c) => ("proved", cs(c)),
            Named::Different(c) => ("different", cs(c)),
            Named::Absent(false) => ("absent", vec![]),
            Named::Absent(true) => ("dropped", vec![]),
        }
    }

    fn row(st: &str, f: &str, at: u64, proved: bool, helpers: &[&str]) -> Verdict {
        let st: &'static str = match st {
            "proved" => "proved",
            _ => "different",
        };
        (
            st,
            vec![(
                f.into(),
                at,
                proved,
                helpers.iter().map(|h| h.to_string()).collect(),
            )],
        )
    }

    #[test]
    fn named_proved_and_different() {
        let r = named(NAMED, &named_prog(7));
        assert_eq!(verdict(&r.rows[0].1), row("proved", "__f", 4, true, &[]));
        assert_eq!(verdict(&r.rows[1].1), row("proved", "__g", 2, true, &[]));
        // __g returns 8: both differ (__f by its callee), whatever they look like.
        let r = named(&NAMED.replace("r0 = 7", "r0 = 8"), &named_prog(8));
        assert_eq!(
            verdict(&r.rows[0].1),
            row("different", "__f", 4, false, &[])
        );
        assert_eq!(
            verdict(&r.rows[1].1),
            row("different", "__g", 2, false, &[])
        );
    }

    #[test]
    fn named_helpers_clones_and_absent() {
        // __f calls an outlined helper (returning 8) instead of __g, which is
        // not in the listing at all.
        let asm = NAMED
            .replace("__g", "OUTLINED_FUNCTION_0")
            .replace("r0 = 7", "r0 = 8");
        let r = named(&asm, &named_prog(8));
        assert_eq!(
            verdict(&r.rows[0].1),
            row("different", "__f", 4, false, &["OUTLINED_FUNCTION_0"])
        );
        assert_eq!(r.rows[1].1, Named::Absent(false));
        // A clone of __g (`__g.specialized.1`) is a copy of __g.
        let r = named(&NAMED.replace("__g", "__g.specialized.1"), &named_prog(7));
        assert_eq!(
            verdict(&r.rows[1].1),
            row("proved", "__g.specialized.1", 2, true, &[])
        );
        // Defined but not reached from the entry: dropped from the .so, absent.
        let asm = NAMED.replace("__g", "k") + "__g:\n\texit\n";
        let r = named(&asm, &named_prog(7));
        assert_eq!(r.rows[1].1, Named::Absent(true));
        assert!(names_libcall("memcpy.llvm.42", "memcpy"));
        assert!(!names_libcall("memcpy2", "memcpy") && !names_libcall("__f", "__ff"));
    }

    #[test]
    fn named_stray_syscall_names_its_function() {
        let asm = "\t.text\nentrypoint:\n\tcall sol_memcpy_\n\texit\n";
        let prog = text(&[ins(0x85, 0, 0, generate::SYS_MEMCPY as i32), EXIT]);
        let r = named(asm, &prog);
        assert_eq!(
            r.stray_syscalls,
            [(0, "sol_memcpy_", "entrypoint".to_string())]
        );
        assert!(r.rows.iter().all(|(_, s)| *s == Named::Absent(false)));
        // Inside a libcall (even an unproved copy), it is that libcall's.
        let asm = "\t.text\nentrypoint:\n\tcall __g\n\texit\n__g:\n\tcall sol_memcpy_\n\texit\n";
        let prog = text(&[
            ins(0x85, 0x10, 0, 1),
            EXIT,
            ins(0x85, 0, 0, generate::SYS_MEMCPY as i32),
            EXIT,
        ]);
        assert!(named(asm, &prog).stray_syscalls.is_empty());
    }

    #[test]
    fn similarity_is_lcs() {
        assert_eq!(similarity(&[1, 2, 3, 4], &[1, 2, 3, 4]), 1.0);
        assert_eq!(similarity(&[1, 2, 3, 4], &[1, 9, 3, 4]), 0.75);
        assert_eq!(similarity(&[1, 2], &[1, 2, 3, 4]), 0.5);
    }
}
