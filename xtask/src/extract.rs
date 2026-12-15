//! `xtask extract`: the shipped bytecode of every builtin, as Lean.
//!
//! Writes `lean/Builtins/Generated/Program.lean` (the text segment of the
//! harness `.so`, its vaddr and the `.so`'s SHA-256),
//! `lean/Builtins/Generated/Entries.lean` (each builtin's entry slot) and
//! `lean/Builtins/Generated/Code/<Module>.lean` (each builtin's own code,
//! [`code_of`]: no address, so it changes only with that builtin's bytes). All
//! are a pure function of the `.so`; CI regenerates them and fails on a diff.
//!
//! # Finding a builtin's entry
//!
//! The harness `.so` has no symbol table, so the entries come from the timed
//! window contract (program-test/src/builtins/mod.rs, "The timed window"):
//! between the two `sol_remaining_compute_units` syscalls of a builtin's
//! `run`, the builtin is the only `call` or `callx`.
//!
//! The window is located by running, not by pattern-matching the dispatch:
//! every scenario of the builtin is run from the program entry in the
//! reference VM (`solana-sbpf` 0.23.0 with register tracing, `sbpf_lean_conformance::vm`),
//! so the registry dispatch on the FNV-1a id routes it into that builtin's
//! `run` by construction. On the trace, [`timed_window`] then checks the
//! contract and fails on any deviation:
//!
//! - the run succeeds and executes `sol_remaining_compute_units` exactly
//!   twice, both in the same frame, and the window never returns out of that
//!   frame;
//! - in that frame the window executes exactly one `call` (`src = 1`) or
//!   `callx`, and no other syscall (deeper frames, the builtin's own body, are
//!   unconstrained);
//! - the target is an instruction boundary: inside the text, not the second
//!   slot of an `lddw` (linear verifier walk), and `callx`'s address is
//!   exactly `vaddr + 8 * target`;
//! - statically, a `call`'s target is `pc + 1 + imm`, and a `callx`'s value
//!   comes from an `lddw` of exactly that address through one or more stack
//!   slots: going back from the `callx` in its frame, each step is the last
//!   change of the register, which must be a `mov64` from another register,
//!   an `ldxdw` from an `r10` slot whose last write (by anything, syscalls
//!   included) is an `stxdw` of that frame, or the `lddw` itself
//!   ([`callx_source`]). At least one stack slot is required (the pointer is
//!   `black_box`ed, so it is stored before it is called) and at most 8. In
//!   this build the chain has one slot, or two when `measure_with` spills its
//!   inputs again inside the window (`memset`).
//!
//! All scenarios of a builtin except the fixed-length ones must agree on the
//! target and on `call`/`callx`. The fixed-length windows (a memory builtin's
//! `SUB_FIXED` payload, [`is_fixed`], which must be exactly its `fixed_*`
//! scenarios) call a `fixed::<N>` wrapper instead: they are still checked
//! against the contract, and their targets must differ from the entry.
//! `_harness` must have no call in its window.
//!
//! The report also lists builtins whose bodies are byte-identical (the
//! instructions reachable from the entry without following calls, compared
//! slot by slot), such as `__gedf2`/`__gtdf2` and `memcmp`/`bcmp`: their
//! proofs may share a tactic, and a change to one that does not reach the
//! other shows up there.
//!
//! # `--verify`
//!
//! Without writing anything, checks that the generated files on disk equal
//! what this `.so` gives, that `sbpf-check` was built from them
//! (`sbpf-check --info`: the entries, the `soSha256` label, and the size and
//! FNV-1a 64 checksum that `sbpf-check` computes from the text it runs, so the
//! bytes themselves are compared, not only the label), and then, for every
//! non-fixed scenario of every builtin, calls the builtin directly at its entry with the
//! scenario's arguments in `r1`-`r5` (and its buffers in the heap) in both
//! the Lean model (`sbpf-check`) and the reference VM. They must agree
//! exactly ([`difftest::compare`]: status, CU, register trace, registers,
//! memory) and the result must be the scenario's expected output. The
//! `memcpy` calls that must abort (`program_test::builtins::memcpy::faults()`,
//! `dst == src` above the inline threshold) are called the same way: model and
//! VM must agree, the VM failing with `sol_memcpy_`'s "Overlapping copy" and
//! the model with a syscall fault.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    process::Command,
};

use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use solana_sbpf::ebpf::{MM_HEAP_START, MM_INPUT_START, MM_STACK_START};

use sbpf_lean_conformance::{
    difftest::{self, hexser, Case, Prog},
    elf, generate,
    vm::{self, Mode, RegionSpec},
};

/// How a window reaches the builtin.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Call,
    Callx,
}

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Call => "call",
            Kind::Callx => "callx",
        }
    }
}

/// The one call of a timed window.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WindowCall {
    /// Slot of the `call`/`callx`.
    pub site: u64,
    pub kind: Kind,
    /// Slot it enters.
    pub target: u64,
}

fn slot(text: &[u8], pc: u64) -> [u8; 8] {
    text.get(8 * pc as usize..8 * pc as usize + 8)
        .map(|s| s.try_into().unwrap())
        .unwrap_or([0; 8])
}

fn imm(i: [u8; 8]) -> i32 {
    i32::from_le_bytes(i[4..8].try_into().unwrap())
}

fn off(i: [u8; 8]) -> i16 {
    i16::from_le_bytes(i[2..4].try_into().unwrap())
}

fn dst(i: [u8; 8]) -> usize {
    (i[1] & 0xf) as usize
}

fn src(i: [u8; 8]) -> usize {
    (i[1] >> 4) as usize
}

fn is_remaining(i: [u8; 8]) -> bool {
    i[0] == 0x85 && src(i) == 0 && imm(i) as u32 == generate::SYS_REMAINING
}

fn is_internal_call(i: [u8; 8]) -> bool {
    i[0] == 0x85 && src(i) == 1
}

fn is_syscall(i: [u8; 8]) -> bool {
    i[0] == 0x85 && src(i) == 0
}

/// Classes `ld`, `ldx`, `alu32`, `alu64` write `dst`.
fn writes_dst(i: [u8; 8]) -> bool {
    matches!(i[0] & 7, 0 | 1 | 4 | 7)
}

/// A store (`st`/`stx`): its address and width.
fn store(i: [u8; 8], regs: &[u64; 12]) -> Option<(u64, u64)> {
    if !matches!(i[0] & 7, 2 | 3) {
        return None;
    }
    let width = match i[0] & 0x18 {
        0x00 => 4,
        0x08 => 2,
        0x10 => 1,
        _ => 8,
    };
    Some((regs[dst(i)].wrapping_add(off(i) as i64 as u64), width))
}

/// For every slot, whether it is the second slot of an `lddw` (the verifier's
/// linear walk, sbpf/verifier.rs).
pub fn lddw_tails(text: &[u8]) -> Vec<bool> {
    let n = text.len() / 8;
    let mut tail = vec![false; n];
    let mut pc = 0;
    while pc < n {
        if slot(text, pc as u64)[0] == 0x18 {
            if pc + 1 < n {
                tail[pc + 1] = true;
            }
            pc += 2;
        } else {
            pc += 1;
        }
    }
    tail
}

/// The one `call`/`callx` of the timed window in `trace` (a run of the
/// harness from its entry), `None` if the window has none. Checks the
/// contract (module doc) and returns an error describing any deviation.
pub fn timed_window(
    text: &[u8],
    vaddr: u64,
    tails: &[bool],
    trace: &[[u64; 12]],
) -> Result<Option<WindowCall>, String> {
    let at = |k: usize| slot(text, trace[k][11]);
    // Frame depth before each step.
    let mut depth = Vec::with_capacity(trace.len());
    let mut d = 0usize;
    for k in 0..trace.len() {
        depth.push(d);
        let i = at(k);
        if is_internal_call(i) || i[0] == 0x8d {
            d += 1;
        } else if i[0] == 0x95 && d > 0 {
            d -= 1;
        }
    }
    let reads: Vec<usize> = (0..trace.len()).filter(|&k| is_remaining(at(k))).collect();
    let [s1, s2] = reads[..] else {
        return Err(format!(
            "{} sol_remaining_compute_units calls (want 2)",
            reads.len()
        ));
    };
    let d0 = depth[s1];
    if depth[s2] != d0 || (s1..s2).any(|k| depth[k] < d0) {
        return Err("the two compute-meter reads are not in one frame".into());
    }
    let window = || (s1 + 1..s2).filter(|&k| depth[k] == d0);
    let calls: Vec<usize> = window()
        .filter(|&k| is_internal_call(at(k)) || at(k)[0] == 0x8d)
        .collect();
    if let Some(k) = window().find(|&k| is_syscall(at(k))) {
        return Err(format!(
            "syscall at slot {} inside the window",
            trace[k][11]
        ));
    }
    let k = match calls[..] {
        [] => return Ok(None),
        [k] => k,
        _ => {
            return Err(format!(
                "{} calls in the window, at slots {:?} (want 1)",
                calls.len(),
                calls.iter().map(|&k| trace[k][11]).collect::<Vec<_>>()
            ))
        }
    };
    let site = trace[k][11];
    let i = at(k);
    let target = trace[k + 1][11];
    if depth[k + 1] != d0 + 1 {
        return Err(format!("the call at slot {site} did not enter a frame"));
    }
    if target as usize >= tails.len() || tails[target as usize] {
        return Err(format!(
            "the call at slot {site} targets slot {target}, not an instruction boundary"
        ));
    }
    let kind = if is_internal_call(i) {
        let stat = site as i64 + 1 + imm(i) as i64;
        if stat != target as i64 {
            return Err(format!(
                "call at slot {site}: pc + 1 + imm = {stat}, but the run entered {target}"
            ));
        }
        Kind::Call
    } else {
        let r = dst(i);
        let addr = trace[k][r];
        if addr != vaddr + 8 * target {
            return Err(format!(
                "callx at slot {site}: r{r} = {addr:#x} is not the address of slot {target}"
            ));
        }
        callx_source(text, trace, &depth, d0, s1, k, r, addr)
            .map_err(|e| format!("callx at slot {site}: {e}"))?;
        Kind::Callx
    };
    Ok(Some(WindowCall { site, kind, target }))
}

/// A syscall's memory write (sol_memcpy_/memmove/memset destination, the
/// sol_memcmp_ result), from the registers before it.
fn syscall_write(i: [u8; 8], regs: &[u64; 12]) -> Option<(u64, u64)> {
    if !is_syscall(i) {
        return None;
    }
    match imm(i) as u32 {
        generate::SYS_MEMCPY | generate::SYS_MEMMOVE | generate::SYS_MEMSET => {
            Some((regs[1], regs[3]))
        }
        generate::SYS_MEMCMP => Some((regs[4], 4)),
        _ => None,
    }
}

/// Check that the `callx` at step `k` (register `r`, value `addr`) takes an
/// `lddw` constant of `addr` through 1 to 8 stack slots (module doc). Returns
/// the number of stack hops.
///
/// Walks back from the `callx` in the frame of the window: the value must
/// reach `r` through `ldxdw` from the stack (`r10`-based), `stxdw` to the
/// stack (the last write to that slot, by anyone, before the load) and
/// `mov64` between registers, starting from an `lddw` of exactly `addr`. An
/// `lddw` reaching the `callx` through registers alone is rejected: the
/// contract is that the pointer goes through `black_box`, i.e. memory.
#[allow(clippy::too_many_arguments)]
fn callx_source(
    text: &[u8],
    trace: &[[u64; 12]],
    depth: &[usize],
    d0: usize,
    s1: usize,
    k: usize,
    r: usize,
    addr: u64,
) -> Result<usize, String> {
    let at = |k: usize| slot(text, trace[k][11]);
    // The steps of this frame instance start after the last shallower step.
    let frame_start = (0..s1).rev().find(|&q| depth[q] < d0).map_or(0, |q| q + 1);
    // The last step of this frame before `before` that changes `reg`: a write
    // to it, or a call (which clobbers r0-r5) or syscall (r0).
    let last_write = |reg: usize, before: usize| {
        (frame_start..before).rev().find(|&q| {
            let i = at(q);
            depth[q] == d0
                && ((writes_dst(i) && dst(i) == reg)
                    || ((is_internal_call(i) || i[0] == 0x8d) && reg <= 5)
                    || (is_syscall(i) && reg == 0))
        })
    };
    let (mut reg, mut before, mut hops) = (r, k, 0);
    loop {
        let j = last_write(reg, before).ok_or(format!(
            "r{reg} is not written in the frame before slot {}",
            trace[before][11]
        ))?;
        let i = at(j);
        let pc = trace[j][11];
        match i[0] {
            0x18 => {
                let lo = imm(i) as u32 as u64;
                let hi = imm(slot(text, pc + 1)) as u32 as u64;
                if (hi << 32 | lo) != addr {
                    return Err(format!(
                        "the lddw at slot {pc} loads {:#x}, not the target",
                        hi << 32 | lo
                    ));
                }
                if hops == 0 {
                    return Err(format!(
                        "the lddw at slot {pc} reaches the callx without a stack slot \
                         (the contract black-boxes the pointer)"
                    ));
                }
                return Ok(hops);
            }
            0xbf => {
                reg = src(i);
                before = j;
            }
            0x79 if src(i) == 10 => {
                let a = trace[j][10].wrapping_add(off(i) as i64 as u64);
                // The last write to the slot, at any depth and by syscalls too.
                let q = (frame_start..j)
                    .rev()
                    .find(|&q| {
                        store(at(q), &trace[q])
                            .or(syscall_write(at(q), &trace[q]))
                            .is_some_and(|(b, w)| b < a + 8 && a < b + w)
                    })
                    .ok_or(format!("no store to the stack slot {a:#x} in the frame"))?;
                let sq = at(q);
                if depth[q] != d0 || sq[0] != 0x7b || src(sq) == 10 || store(sq, &trace[q]).map(|s| s.0) != Some(a) || dst(sq) != 10 {
                    return Err(format!(
                        "the stack slot {a:#x} was last written at slot {} (opcode {:#04x}), not by an stxdw of this frame",
                        trace[q][11], sq[0]
                    ));
                }
                reg = src(sq);
                if trace[q][reg] != addr {
                    return Err(format!("the stxdw at slot {} stores {:#x}, not the target", trace[q][11], trace[q][reg]));
                }
                before = q;
                hops += 1;
            }
            o => {
                return Err(format!(
                    "r{reg} was last changed at slot {pc} by opcode {o:#04x}, not by lddw, mov64 or an ldxdw from the stack"
                ))
            }
        }
        if hops > 8 {
            return Err("more than 8 stack hops".into());
        }
    }
}

/// The entry of one builtin.
pub struct Entry {
    pub name: &'static str,
    pub target: u64,
    pub kind: Kind,
    /// Call sites (one per `run` monomorphization; normally one).
    pub sites: BTreeSet<u64>,
    /// Scenarios that agreed.
    pub scenarios: usize,
    /// `fixed_*` wrapper targets and how many windows called each.
    pub fixed: BTreeMap<u64, usize>,
}

/// The harness: its bytes, text and the program under the tracing loader.
pub struct Harness {
    pub bytes: Vec<u8>,
    pub text: Vec<u8>,
    pub vaddr: u64,
    pub entry: u64,
    pub prog: Prog,
}

pub fn load_harness(so: &Path, loaders: &vm::Loaders) -> Result<Harness, String> {
    let bytes = std::fs::read(so).map_err(|e| format!("{}: {e}", so.display()))?;
    let p = elf::parse(&bytes)?;
    if !p.rodata.is_empty() {
        return Err(format!(
            "{} has a {}-byte rodata segment; Program.lean only models the text (extend \
             xtask/src/extract.rs and the generated file first)",
            so.display(),
            p.rodata.len()
        ));
    }
    let prog = Prog::from_elf("harness".into(), &bytes, loaders)?;
    Ok(Harness {
        text: p.text,
        vaddr: p.vaddr,
        entry: p.entry,
        bytes,
        prog,
    })
}

/// The memory builtins, whose payloads start `[n][sub]`
/// (program-test/src/builtins/mem.rs).
const MEM_BUILTINS: [&str; 5] = ["bcmp", "memcmp", "memcpy", "memmove", "memset"];

/// Whether scenario `data` of builtin `name` is a fixed-length one: a memory
/// builtin's `SUB_FIXED` payload, whose window calls a `fixed::<N>` wrapper
/// rather than the builtin. Only these are left out of the entry search,
/// `--verify` and `cu-bounds`; [`find_entries`] checks that they are exactly
/// the `fixed_*` scenarios.
fn is_fixed(name: &str, data: &[u8]) -> bool {
    let p = data.get(program_test::wire::HEADER_LEN..).unwrap_or(&[]);
    MEM_BUILTINS.contains(&name)
        && p.get(8..16).is_some_and(|w| {
            u64::from_le_bytes(w.try_into().unwrap())
                == program_test::builtins::mem::SUB_FIXED as u64
        })
}

/// Find every builtin's entry (module doc).
pub fn find_entries(h: &Harness) -> Result<Vec<Entry>, String> {
    use program_test::host::HARNESS;
    use program_test::registry::BUILTINS;
    let tails = lddw_tails(&h.text);
    let mut out = Vec::new();
    let mut errors = Vec::new();
    for b in BUILTINS.iter().chain(std::iter::once(&HARNESS)) {
        let mut found: BTreeMap<(u64, &str), (usize, BTreeSet<u64>)> = BTreeMap::new();
        let mut fixed: BTreeMap<u64, usize> = BTreeMap::new();
        for sc in (b.scenarios)() {
            let case =
                crate::difftest::harness_case(format!("{}/{}", b.name, sc.name), h.entry, &sc.data);
            let is_fixed = is_fixed(b.name, &sc.data);
            if is_fixed != sc.name.starts_with("fixed_") {
                errors.push(format!(
                    "{}: a fixed_* name must mark exactly the SUB_FIXED payloads of a memory builtin \
                     (name {}, SUB_FIXED payload: {is_fixed})",
                    case.name, sc.name
                ));
                continue;
            }
            let run = vm::run(
                &h.prog.traced,
                &case.regions,
                &case.regs,
                case.cu,
                Mode::Interpreted,
            );
            if run.result.as_ref().ok() != Some(&0) {
                errors.push(format!(
                    "{}: the scenario fails in the reference VM ({})",
                    case.name,
                    run.result
                        .as_ref()
                        .map_or_else(vm::fault_name, |v| format!("r0 = {v}"))
                ));
                continue;
            }
            match timed_window(&h.text, h.vaddr, &tails, &run.trace) {
                Err(e) => errors.push(format!("{}: {e}", case.name)),
                Ok(None) if b.name == HARNESS.name => {}
                Ok(None) => errors.push(format!("{}: no call in the timed window", case.name)),
                Ok(Some(c)) if b.name == HARNESS.name => errors.push(format!(
                    "{}: the _harness window calls slot {}",
                    case.name, c.target
                )),
                Ok(Some(c)) if is_fixed => {
                    *fixed.entry(c.target).or_default() += 1;
                }
                Ok(Some(c)) => {
                    let e = found.entry((c.target, c.kind.name())).or_default();
                    e.0 += 1;
                    e.1.insert(c.site);
                }
            }
        }
        if b.name == HARNESS.name {
            continue;
        }
        let ((target, kind), (scenarios, sites)) = match found.len() {
            1 => found.into_iter().next().unwrap(),
            0 => {
                errors.push(format!("{}: no non-fixed scenario reached a call", b.name));
                continue;
            }
            _ => {
                errors.push(format!(
                    "{}: the scenarios disagree on the entry: (slot, kind) -> scenarios {:?}",
                    b.name,
                    found.iter().map(|(k, v)| (*k, v.0)).collect::<Vec<_>>()
                ));
                continue;
            }
        };
        if fixed.contains_key(&target) {
            errors.push(format!(
                "{}: a fixed_* window calls the entry {target} directly (expected a wrapper)",
                b.name
            ));
        }
        out.push(Entry {
            name: b.name,
            target,
            kind: if kind == "call" {
                Kind::Call
            } else {
                Kind::Callx
            },
            sites,
            scenarios,
            fixed,
        });
    }
    if errors.is_empty() {
        Ok(out)
    } else {
        Err(errors.join("\n"))
    }
}

/// FNV-1a 64 (`sbpf-check --info`'s `textFnv1a64`, Sbpf/Check.lean in sbpf-lean).
pub fn fnv1a64(b: &[u8]) -> u64 {
    b.iter().fold(0xcbf2_9ce4_8422_2325, |h, &x| {
        (h ^ x as u64).wrapping_mul(0x0100_0000_01b3)
    })
}

pub fn sha256_hex(b: &[u8]) -> String {
    hexser::encode(&Sha256::digest(b))
}

/// Bytes per `Nat` chunk of the generated text (see Sbpf/Chunks.lean in sbpf-lean).
pub const CHUNK: usize = 1024;

const HEADER: &str =
    "/-! Generated by `xtask extract` (xtask/src/extract.rs) from the harness `.so`
(program-test/target/bpfel-unknown-none/release/libprogram_test.so). Do not edit: CI
regenerates this file and fails on any difference. -/";

/// `Program.lean`. Its `soSha256` is a label for people and for
/// `sbpf-check --info`: nothing in Lean checks it against `chunks`. `--verify`
/// compares the text itself (`textSize`, `textFnv1a64`).
pub fn program_lean(h: &Harness) -> String {
    program_lean_of(&h.bytes, &h.text, h.vaddr)
}

/// [`program_lean`] of a `.so`'s bytes, text and text vaddr.
pub fn program_lean_of(bytes: &[u8], text: &[u8], vaddr: u64) -> String {
    program_lean_in(bytes, text, vaddr, HEADER, "Builtins.Generated")
}

/// [`program_lean_of`] with another module doc and namespace (`xtask verify-so --lean`:
/// any program's text, to run or prove its copies of the libcalls).
pub fn program_lean_in(bytes: &[u8], text: &[u8], vaddr: u64, header: &str, ns: &str) -> String {
    let mut s = String::new();
    s.push_str("import Sbpf.Chunks\nimport Sbpf.State\n\n");
    s.push_str(header);
    s.push_str(&format!("\n\nnamespace {ns}\n\n"));
    s.push_str(&format!(
        "/-- SHA-256 of the `.so` this file was extracted from. -/\ndef soSha256 : String :=\n  \"{}\"\n\n",
        sha256_hex(bytes)
    ));
    s.push_str(&format!(
        "/-- Virtual address of the text segment (the `PF_X` program header). -/\ndef vaddr : BitVec 64 := {:#x}\n\n",
        vaddr
    ));
    s.push_str(&format!(
        "/-- Size of the text segment in bytes ({} slots). -/\ndef textSize : Nat := {}\n\n",
        text.len() / 8,
        text.len()
    ));
    s.push_str(&format!(
        "/-- The text segment in {CHUNK}-byte chunks, each a little-endian `Nat`: byte `i` of the\ntext is `Sbpf.natByte (chunks.getD (i / {CHUNK}) 0) (i % {CHUNK})` (`Sbpf.byteAt_ofChunks`). -/\ndef chunks : Array Nat := #[\n"
    ));
    let n = text.len().div_ceil(CHUNK);
    for (k, c) in text.chunks(CHUNK).enumerate() {
        let mut be = c.to_vec();
        be.reverse();
        let hex = hexser::encode(&be);
        let hex = hex.trim_start_matches('0');
        s.push_str("  0x");
        s.push_str(if hex.is_empty() { "0" } else { hex });
        s.push_str(if k + 1 < n { ",\n" } else { "]\n\n" });
    }
    s.push_str(&format!(
        "/-- The text segment. -/\ndef text : ByteArray := Sbpf.ofChunks chunks {CHUNK} textSize\n\n"
    ));
    let what = if header == HEADER {
        "harness program"
    } else {
        "program"
    };
    s.push_str(&format!(
        "/-- The {what} as the model runs it. -/\ndef program : Sbpf.Program := {{ text, vaddr }}\n\n"
    ));
    s.push_str(&format!("end {ns}\n"));
    s
}

/// `Entries.lean`.
pub fn entries_lean(entries: &[Entry]) -> String {
    let mut s = String::new();
    s.push_str(HEADER);
    s.push_str(
        "\n\nnamespace Builtins.Generated\n\n/-- The entry slot of each builtin (by its `program-test` registry name): the target\nof the one `call`/`callx` in the timed window of its harness wrapper. See\nxtask/src/extract.rs for how it is found and checked. -/\ndef entry : String → Option Nat\n",
    );
    for e in entries {
        let sites: Vec<String> = e.sites.iter().map(u64::to_string).collect();
        s.push_str(&format!(
            "  | \"{}\" => some {}  -- {} at slot {}\n",
            e.name,
            e.target,
            e.kind.name(),
            sites.join(", ")
        ));
    }
    s.push_str("  | _ => none\n\n/-- The builtins `entry` knows, in registry order. -/\ndef builtins : List String :=\n  [");
    s.push_str(
        &entries
            .iter()
            .map(|e| format!("\"{}\"", e.name))
            .collect::<Vec<_>>()
            .join(", "),
    );
    s.push_str("]\n\nend Builtins.Generated\n");
    s
}

/// The slots reachable from `entry` without following calls (jumps and
/// fall-through, an `lddw` taking two slots, `exit` ending a path), sorted.
/// `None` if a path leaves the text.
pub fn body(text: &[u8], entry: u64) -> Option<BTreeSet<u64>> {
    let n = (text.len() / 8) as u64;
    let mut seen = BTreeSet::new();
    let mut todo = vec![entry];
    while let Some(pc) = todo.pop() {
        if pc >= n {
            return None;
        }
        if !seen.insert(pc) {
            continue;
        }
        let i = slot(text, pc);
        let jump = pc as i64 + 1 + off(i) as i64;
        match (i[0], i[0] & 7) {
            (0x95, _) => {}
            (0x18, _) => {
                seen.insert(pc + 1);
                todo.push(pc + 2);
            }
            (0x05, _) => todo.push(u64::try_from(jump).ok()?),
            (0x85 | 0x8d, _) => todo.push(pc + 1),
            (_, 5 | 6) => {
                todo.push(u64::try_from(jump).ok()?);
                todo.push(pc + 1);
            }
            _ => todo.push(pc + 1),
        }
    }
    Some(seen)
}

/// Groups (of two or more) of builtins whose bodies ([`body`]) are
/// byte-identical: the same slots relative to the entry, holding the same
/// bytes. Jumps are pc-relative, so such bodies run the same instructions (a
/// `call` in them reaches the same relative slot, which need not hold the same
/// function). Builtins sharing an entry are reported separately.
pub fn identical_bodies(text: &[u8], entries: &[Entry]) -> Vec<Vec<&'static str>> {
    let mut groups: BTreeMap<Vec<(u64, [u8; 8])>, Vec<&'static str>> = BTreeMap::new();
    let mut targets = BTreeSet::new();
    for e in entries.iter().filter(|e| targets.insert(e.target)) {
        let Some(b) = body(text, e.target) else {
            continue;
        };
        let key = b
            .iter()
            .map(|&pc| (pc - e.target, slot(text, pc)))
            .collect();
        groups.entry(key).or_default().push(e.name);
    }
    groups.into_values().filter(|g| g.len() > 1).collect()
}

fn report(entries: &[Entry], text: &[u8]) {
    println!(
        "  {:<12} {:>6}  {:<5}  {:<10} {:>9}  fixed_* wrapper targets (slot: windows)",
        "builtin", "entry", "kind", "site", "scenarios"
    );
    for e in entries {
        let sites: Vec<String> = e.sites.iter().map(u64::to_string).collect();
        println!(
            "  {:<12} {:>6}  {:<5}  {:<10} {:>9}  {:?}",
            e.name,
            e.target,
            e.kind.name(),
            sites.join(","),
            e.scenarios,
            e.fixed
        );
    }
    let mut by_target: BTreeMap<u64, Vec<&str>> = BTreeMap::new();
    for e in entries {
        by_target.entry(e.target).or_default().push(e.name);
    }
    for (t, names) in by_target.iter().filter(|(_, v)| v.len() > 1) {
        println!("  note: {names:?} share the entry {t}");
    }
    for names in identical_bodies(text, entries) {
        let len = body(
            text,
            entries.iter().find(|e| e.name == names[0]).unwrap().target,
        )
        .map_or(0, |b| b.len());
        println!("  note: {names:?} have byte-identical bodies ({len} slots each)");
    }
}

/// The generated files: (path relative to the output directory, contents).
type Files = Vec<(String, String)>;

/// Directory of the per-builtin code modules, relative to the output directory.
pub const CODE_DIR: &str = "Code";

/// A builtin's code, as `Builtins/Generated/Code/<Module>.lean` holds it: the
/// slots from its entry through the last slot [`body`] reaches (without
/// following calls), with the `imm` of every internal call set to 0, and the
/// call sites (slot offset, target slot).
pub struct CodeOf {
    pub slots: u64,
    pub bytes: Vec<u8>,
    pub calls: Vec<(u64, u64)>,
}

/// [`CodeOf`] of the function at `entry`. Its bytes depend on nothing but the
/// function: an internal call's `imm` (the distance to its callee, the one
/// field the layout decides) is zeroed, and no address is recorded.
pub fn code_of(text: &[u8], entry: u64) -> Result<CodeOf, String> {
    let b = body(text, entry).ok_or_else(|| format!("a path from slot {entry} leaves the text"))?;
    let last = *b.iter().next_back().unwrap();
    if *b.iter().next().unwrap() != entry {
        return Err(format!(
            "slot {entry}: a path reaches a slot before the entry"
        ));
    }
    let slots = last + 1 - entry;
    let mut bytes = text[8 * entry as usize..8 * (last + 1) as usize].to_vec();
    let mut calls = Vec::new();
    let tails = lddw_tails(text);
    for k in 0..slots {
        let pc = entry + k;
        if tails[pc as usize] {
            continue;
        }
        let i = slot(text, pc);
        if is_internal_call(i) {
            calls.push((k, (pc as i64 + 1 + imm(i) as i64) as u64));
            let at = 8 * k as usize + 4;
            bytes[at..at + 4].copy_from_slice(&[0; 4]);
        }
    }
    Ok(CodeOf {
        slots,
        bytes,
        calls,
    })
}

/// The module (file) name of a builtin's code: `fminimum_num` -> `FminimumNum`.
pub fn code_module(name: &str) -> String {
    name.split('_')
        .map(|w| {
            let mut c = w.chars();
            c.next()
                .map(|f| f.to_ascii_uppercase().to_string() + c.as_str())
                .unwrap_or_default()
        })
        .collect()
}

const CODE_HEADER: &str =
    "/-! Generated by `xtask extract` (xtask/src/extract.rs) from the harness `.so`. Do not edit:
CI regenerates this file and fails on any difference. It holds this builtin's code alone, with
no address, so it changes only when the code does (`Builtins/Code.lean`). -/";

/// `Code/<Module>.lean` of the builtin `name` at `entry`: its [`CodeOf`] as
/// `Builtins.Generated.Code.<name> : Sbpf.Code`.
pub fn code_lean(name: &str, c: &CodeOf, entries: &[Entry]) -> String {
    let mut s = String::new();
    s.push_str("import Builtins.Code\n\n");
    s.push_str(CODE_HEADER);
    s.push_str("\n\nnamespace Builtins.Generated.Code\n\n");
    let calls = if c.calls.is_empty() {
        "no internal call".to_string()
    } else {
        let list: Vec<String> = c
            .calls
            .iter()
            .map(|(k, t)| {
                let callee = entries
                    .iter()
                    .find(|e| e.target == *t)
                    .map_or("a function that is not a builtin".to_string(), |e| {
                        format!("`{}`", e.name)
                    });
                format!("slot {k} calls {callee}")
            })
            .collect();
        format!("internal calls (`imm` set to 0): {}", list.join(", "))
    };
    s.push_str(&format!(
        "/-- The code of `{name}`: {} slots; {calls}. -/\ndef {name} : Sbpf.Code where\n",
        c.slots
    ));
    let mut be = c.bytes.clone();
    be.reverse();
    let hex = hexser::encode(&be);
    let hex = hex.trim_start_matches('0');
    s.push_str(&format!(
        "  bytes := 0x{}\n  len := {}\n\nend Builtins.Generated.Code\n",
        if hex.is_empty() { "0" } else { hex },
        c.slots
    ));
    s
}

fn generated(so: &Path) -> Result<(Harness, Vec<Entry>, Files), String> {
    let loaders = vm::loaders();
    let h = load_harness(so, &loaders)?;
    println!(
        "harness .so: {} ({} bytes, sha256 {}), text {} slots at {:#x}",
        so.display(),
        h.bytes.len(),
        sha256_hex(&h.bytes),
        h.text.len() / 8,
        h.vaddr
    );
    let entries = find_entries(&h)?;
    report(&entries, &h.text);
    let mut files = vec![
        ("Program.lean".to_string(), program_lean(&h)),
        ("Entries.lean".to_string(), entries_lean(&entries)),
    ];
    for e in &entries {
        let c = code_of(&h.text, e.target).map_err(|err| format!("{}: {err}", e.name))?;
        files.push((
            format!("{CODE_DIR}/{}.lean", code_module(e.name)),
            code_lean(e.name, &c, &entries),
        ));
    }
    Ok((h, entries, files))
}

/// The `.lean` files in `out/Code` that `files` does not generate.
fn extra_code_files(out: &Path, files: &Files) -> Result<Vec<std::path::PathBuf>, String> {
    let dir = out.join(CODE_DIR);
    let Ok(rd) = std::fs::read_dir(&dir) else {
        return Ok(vec![]);
    };
    let mut extra = Vec::new();
    for f in rd {
        let p = f.map_err(|e| format!("{}: {e}", dir.display()))?.path();
        let rel = format!(
            "{CODE_DIR}/{}",
            p.file_name().unwrap_or_default().to_string_lossy()
        );
        if p.extension().is_some_and(|x| x == "lean") && !files.iter().any(|(n, _)| *n == rel) {
            extra.push(p);
        }
    }
    extra.sort();
    Ok(extra)
}

/// `xtask extract`.
pub fn extract(so: &Path, out: &Path) -> Result<(), String> {
    let (_, _, files) = generated(so)?;
    std::fs::create_dir_all(out.join(CODE_DIR)).map_err(|e| format!("{}: {e}", out.display()))?;
    for p in extra_code_files(out, &files)? {
        std::fs::remove_file(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        println!("removed {}", p.display());
    }
    for (name, body) in &files {
        let p = out.join(name);
        if std::fs::read_to_string(&p).ok().as_deref() == Some(body.as_str()) {
            continue;
        }
        std::fs::write(&p, body).map_err(|e| format!("{}: {e}", p.display()))?;
        println!("wrote {}", p.display());
    }
    Ok(())
}

/// Byte guarding the heap buffers of `--verify` (as `program-test`'s `Scratch`).
const GUARD: u8 = 0xA5;
/// Heap bytes initialized (guards plus the destination buffer).
const HEAP_INIT: usize = 1024;
/// `sbpf-check`'s stack (Sbpf/Check.lean in sbpf-lean).
const STACK_LEN: u64 = 64 * 4096;
const CU: u64 = 1_400_000;

/// A direct call of a builtin for one scenario: arguments, the memory besides
/// the stack, and the scenario's expected result.
struct Call {
    args: Vec<u64>,
    /// Read-only inputs at `MM_INPUT_START`.
    input: Vec<u8>,
    /// The writable buffer: its initial bytes at `MM_HEAP_START + 8` (guards
    /// around it), and what the call must leave there.
    heap: Option<(Vec<u8>, Vec<u8>)>,
    expect: Expect,
}

enum Expect {
    /// `r0` equals.
    R0(u64),
    /// `r0` is a NaN.
    Nan,
    /// `r0` is a zero-extended f32 NaN (`__truncdfsf2`).
    Nan32,
    /// `(r0, r2)` equals (an i128 result, low word first).
    Pair(u64, u64),
    /// `r0 as i64 >= 0` (`__gedf2`) or `> 0` (`__gtdf2`) is the bool.
    Ge(bool),
    Gt(bool),
    /// The sign of `r0 as i32` (`memcmp`).
    Sign(i64),
    /// Whether `r0 as i32 == 0` (`bcmp`).
    Zero(bool),
}

fn heap_buf() -> u64 {
    MM_HEAP_START + 8
}

fn padded(n: usize) -> usize {
    n.next_multiple_of(8)
}

/// The direct call of scenario `data` of builtin `name`, `None` for a
/// `MODE_SKIP` scenario. Mirrors each builtin's `run` in
/// program-test/src/builtins/ (payload layout, arguments, check).
fn call_of(name: &str, data: &[u8]) -> Result<Option<Call>, String> {
    use program_test::wire::{MODE_EXACT, MODE_NAN, MODE_SKIP};
    let mode = data[8];
    if mode == MODE_SKIP {
        return Ok(None);
    }
    let p = &data[program_test::wire::HEADER_LEN..];
    let w = |k: usize| -> u64 {
        p.get(8 * k..8 * k + 8)
            .map_or(0, |b| u64::from_le_bytes(b.try_into().unwrap()))
    };
    let bytes = |at: usize, n: usize| p.get(at..at + n).unwrap_or(&[]).to_vec();
    let exact = |v: u64| match mode {
        MODE_EXACT => Ok(Expect::R0(v)),
        MODE_NAN => Ok(Expect::Nan),
        m => Err(format!("mode {m}")),
    };
    let scalar = |args: Vec<u64>, expect| Call {
        args,
        input: vec![],
        heap: None,
        expect,
    };
    let mem_mode = || {
        if mode == MODE_EXACT {
            Ok(())
        } else {
            Err(format!("mode {mode}"))
        }
    };
    let (n, sub) = (w(0) as usize, w(1));
    let dyn_only = || {
        if sub == program_test::builtins::mem::SUB_DYN as u64 {
            Ok(())
        } else {
            Err("not a SUB_DYN payload".to_string())
        }
    };
    Ok(Some(match name {
        "adddf3" | "subdf3" | "muldf3" | "divdf3" => scalar(vec![w(0), w(1)], exact(w(2))?),
        "negdf2" | "fixunsdfdi" | "floatundidf" => scalar(vec![w(0)], exact(w(1))?),
        "fixdfdi" | "floatdidf" | "floatsidf" | "floatunsidf" => scalar(vec![w(0)], exact(w(1))?),
        "floor" | "ceil" | "trunc" | "round" | "rint" => scalar(vec![w(0)], exact(w(1))?),
        "gedf2" => scalar(vec![w(0), w(1)], Expect::Ge(w(2) == 1)),
        "gtdf2" => scalar(vec![w(0), w(1)], Expect::Gt(w(2) == 1)),
        "eqdf2" | "ledf2" | "ltdf2" | "nedf2" | "unorddf2" => {
            scalar(vec![w(0), w(1)], exact(w(2))?)
        }
        "fdim" | "fmaximum" | "fmaximum_num" | "fminimum" | "fminimum_num" => {
            scalar(vec![w(0), w(1)], exact(w(2))?)
        }
        "powidf2" => scalar(vec![w(0), w(1)], exact(w(2))?),
        "gesf2" => scalar(vec![w(0), w(1)], Expect::Ge(w(2) == 1)),
        "gtsf2" => scalar(vec![w(0), w(1)], Expect::Gt(w(2) == 1)),
        "eqsf2" | "lesf2" | "ltsf2" | "nesf2" | "unordsf2" => {
            scalar(vec![w(0), w(1)], exact(w(2))?)
        }
        "extendsfdf2" => scalar(vec![w(0)], exact(w(1))?),
        "divsf3" => scalar(vec![w(0), w(1)], exact(w(2))?),
        "fixunssfdi" | "fixsfdi" | "floatundisf" | "floatdisf" | "floatunsisf" | "floatsisf" => {
            scalar(vec![w(0)], exact(w(1))?)
        }
        "floorf" | "ceilf" | "truncf" | "roundf" | "rintf" => scalar(vec![w(0)], exact(w(1))?),
        "fmod" => scalar(vec![w(0), w(1)], exact(w(2))?),
        "fmodf" => scalar(
            vec![w(0), w(1)],
            match mode {
                MODE_NAN => Expect::Nan32,
                _ => exact(w(2))?,
            },
        ),
        "truncdfsf2" => scalar(
            vec![w(0)],
            match mode {
                MODE_NAN => Expect::Nan32,
                _ => exact(w(1))?,
            },
        ),
        "fixunsdfti" | "fixdfti" | "fixunssfti" | "fixsfti" => {
            mem_mode()?;
            scalar(vec![w(0)], Expect::Pair(w(1), w(2)))
        }
        "floatuntidf" | "floattidf" | "floatuntisf" | "floattisf" => {
            scalar(vec![w(0), w(1)], exact(w(2))?)
        }
        "fmaximum_numf" | "fmaximumf" | "fminimum_numf" | "fminimumf" | "mulsf3" | "addsf3"
        | "subsf3" | "fdimf" | "powisf2" => scalar(
            vec![w(0), w(1)],
            match mode {
                MODE_NAN => Expect::Nan32,
                _ => exact(w(2))?,
            },
        ),
        "sqrt" | "sqrtf" | "cbrtf" | "cbrt" => scalar(vec![w(0)], exact(w(1))?),
        "fma" | "fmaf" => scalar(vec![w(0), w(1), w(2)], exact(w(3))?),
        "multi3" | "udivti3" | "umodti3" | "divti3" | "modti3" => {
            mem_mode()?;
            scalar(vec![w(0), w(1), w(2), w(3)], Expect::Pair(w(4), w(5)))
        }
        "memcpy" => {
            mem_mode()?;
            // `SUB_SAME`: the same call with `src == dst` (the payload's `src`
            // equals `dst`), so `src` points at the heap buffer too. The
            // `same_ptr_*` scenarios are inline lengths; the longer ones are
            // `memcpy::faults()`, which `verify` checks abort.
            let same = sub == program_test::builtins::mem::SUB_SAME as u64;
            if !same {
                dyn_only()?;
            }
            let src = bytes(16, n);
            let init = bytes(16 + padded(n), n);
            let expected = bytes(16 + 2 * padded(n), n);
            let (src_ptr, input) = if same {
                (heap_buf(), vec![])
            } else {
                (MM_INPUT_START, src)
            };
            Call {
                args: vec![heap_buf(), src_ptr, n as u64],
                input,
                heap: Some((init, expected)),
                expect: Expect::R0(heap_buf()),
            }
        }
        "memmove" => {
            mem_mode()?;
            dyn_only()?;
            let offset = w(2) as i64;
            let len = n + offset.unsigned_abs() as usize;
            let init = bytes(24, len);
            let expected = bytes(24 + padded(len), len);
            let shift = offset.unsigned_abs();
            let (dst, src) = if offset < 0 {
                (heap_buf(), heap_buf() + shift)
            } else {
                (heap_buf() + shift, heap_buf())
            };
            Call {
                args: vec![dst, src, n as u64],
                input: vec![],
                heap: Some((init, expected)),
                expect: Expect::R0(dst),
            }
        }
        "memset" => {
            mem_mode()?;
            dyn_only()?;
            let init = bytes(24, n);
            let expected = bytes(24 + padded(n), n);
            Call {
                args: vec![heap_buf(), w(2), n as u64],
                input: vec![],
                heap: Some((init, expected)),
                expect: Expect::R0(heap_buf()),
            }
        }
        "memcmp" | "bcmp" => {
            mem_mode()?;
            dyn_only()?;
            let mut input = bytes(16, n);
            input.resize(padded(n), 0);
            input.extend(bytes(16 + padded(n), n));
            let expected = w(2 + 2 * padded(n) / 8) as i64;
            Call {
                args: vec![MM_INPUT_START, MM_INPUT_START + padded(n) as u64, n as u64],
                input,
                heap: None,
                expect: if name == "memcmp" {
                    Expect::Sign(expected)
                } else {
                    Expect::Zero(expected == 0)
                },
            }
        }
        _ => return Err(format!("no direct-call setup for builtin {name}")),
    }))
}

/// The regions of a direct call (stack first, as `sbpf-check` adds it).
fn regions_of(c: &Call) -> Vec<RegionSpec> {
    let mut heap = vec![GUARD; HEAP_INIT];
    if let Some((init, _)) = &c.heap {
        heap[8..8 + init.len()].copy_from_slice(init);
    }
    let mut v = vec![
        RegionSpec {
            vaddr: MM_STACK_START,
            len: STACK_LEN,
            writable: true,
            data: vec![],
        },
        RegionSpec {
            vaddr: MM_HEAP_START,
            len: 32 * 1024,
            writable: true,
            data: heap,
        },
    ];
    if !c.input.is_empty() {
        v.push(RegionSpec {
            vaddr: MM_INPUT_START,
            len: c.input.len() as u64,
            writable: false,
            data: c.input.clone(),
        });
    }
    v
}

/// The bytes `[addr, addr + n)` from a model outcome's `mem` ranges.
fn model_bytes(m: &Value, addr: u64, n: usize) -> Option<Vec<u8>> {
    if n == 0 {
        return Some(vec![]);
    }
    for e in m["mem"].as_array()? {
        let start = e[0].as_u64()?;
        let b = hexser::decode(e[1].as_str()?).ok()?;
        if addr >= start && addr + n as u64 <= start + b.len() as u64 {
            let o = (addr - start) as usize;
            return Some(b[o..o + n].to_vec());
        }
    }
    None
}

/// Whether the model's outcome is the scenario's expected result.
fn expected(c: &Call, m: &Value, vm_heap: &[u8]) -> Result<(), String> {
    if m["status"] != "exit" {
        return Err(format!("status {}", m["status"]));
    }
    let reg = |k: usize| m["regs"][k].as_u64().unwrap_or(0);
    let r0 = reg(0);
    let ok = match c.expect {
        Expect::R0(v) => r0 == v,
        Expect::Nan => r0 & !(1 << 63) > 0x7FF0_0000_0000_0000,
        Expect::Nan32 => r0 >> 32 == 0 && r0 & 0x7FFF_FFFF > 0x7F80_0000,
        Expect::Pair(lo, hi) => (r0, reg(2)) == (lo, hi),
        Expect::Ge(b) => (r0 as i64 >= 0) == b,
        Expect::Gt(b) => (r0 as i64 > 0) == b,
        Expect::Sign(s) => i64::from((r0 as i32).signum()) == s,
        Expect::Zero(z) => (r0 as i32 == 0) == z,
    };
    if !ok {
        return Err(format!("r0 = {r0:#x} (r2 = {:#x})", reg(2)));
    }
    if let Some((init, want)) = &c.heap {
        let got = model_bytes(m, heap_buf(), want.len())
            .ok_or("the model did not report the destination")?;
        if &got != want {
            return Err(format!(
                "destination {} != expected {}",
                hexser::encode(&got),
                hexser::encode(want)
            ));
        }
        // Nothing else in the heap changed (checked on the VM's memory,
        // which `difftest::compare` showed equal to the model's).
        let mut heap = vec![GUARD; HEAP_INIT];
        heap[8..8 + init.len()].copy_from_slice(init);
        heap[8..8 + want.len()].copy_from_slice(want);
        heap.resize(vm_heap.len(), 0);
        if heap != vm_heap {
            return Err("the call wrote outside its destination".into());
        }
    }
    Ok(())
}

/// Whether a call that must abort did: the VM with `sol_memcpy_`'s overlap
/// error, the model with a syscall fault.
fn overlap_fault(vm: &Result<u64, solana_sbpf::error::EbpfError>, m: &Value) -> Result<(), String> {
    match vm {
        Err(solana_sbpf::error::EbpfError::SyscallError(e))
            if e.to_string() == "Overlapping copy" => {}
        other => return Err(format!("the VM gave {other:?}, not \"Overlapping copy\"")),
    }
    if m["status"] != "fault" || m["fault"] != "syscall" {
        return Err(format!(
            "model status {} (fault {}), not a syscall fault",
            m["status"], m["fault"]
        ));
    }
    Ok(())
}

/// Run `sbpf-check name -` on `scenarios`; one outcome per scenario.
fn sbpf_check(exe: &Path, args: &[&str], stdin: Option<&Value>) -> Result<Vec<Value>, String> {
    use std::io::Write;
    use std::process::Stdio;
    let mut child = Command::new(exe)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .map_err(|e| format!("cannot run {}: {e}", exe.display()))?;
    {
        let mut si = child.stdin.take().unwrap();
        if let Some(v) = stdin {
            serde_json::to_writer(&mut si, v).map_err(|e| e.to_string())?;
            si.write_all(b"\n").map_err(|e| e.to_string())?;
        }
    }
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("{} {args:?}: {}", exe.display(), out.status));
    }
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|l| serde_json::from_str(l).map_err(|e| format!("sbpf-check output: {e}: {l}")))
        .collect()
}

/// `xtask extract --verify` (module doc).
pub fn verify(so: &Path, out: &Path, exe: &Path) -> Result<(), String> {
    use program_test::registry::BUILTINS;
    let (h, entries, files) = generated(so)?;
    // 1. Freshness of the files on disk.
    let mut stale = Vec::new();
    for (name, body) in &files {
        let p = out.join(name);
        if std::fs::read_to_string(&p).ok().as_deref() != Some(body.as_str()) {
            stale.push(p.display().to_string());
        }
    }
    for p in extra_code_files(out, &files)? {
        stale.push(format!("{} (no such builtin)", p.display()));
    }
    if !stale.is_empty() {
        return Err(format!(
            "stale generated files (run `xtask extract`): {}",
            stale.join(", ")
        ));
    }
    println!("generated files: up to date");
    // 2. sbpf-check was built from them: the entries, the `soSha256` label,
    // and the text it runs (size and checksum computed by sbpf-check).
    let info = sbpf_check(exe, &["--info"], None)?;
    let want = json!({
        "soSha256": sha256_hex(&h.bytes),
        "entries": entries.iter().map(|e| (e.name.to_string(), json!(e.target))).collect::<serde_json::Map<_, _>>(),
        "textSize": h.text.len(),
        "textFnv1a64": fnv1a64(&h.text),
    });
    if info.first() != Some(&want) {
        return Err(format!(
            "{} was not built from the current generated files (run `lake build sbpf-check` in lean/): it reports {:?}",
            exe.display(),
            info.first()
        ));
    }
    println!("sbpf-check: built from them");
    // 3. Every non-fixed scenario, called directly, model vs VM vs expected.
    let loaders = vm::loaders();
    let mut failures = Vec::new();
    println!(
        "  {:<12} {:>6} {:>9} {:>10} {:>12}  first scenario: model r0, CU used",
        "builtin", "entry", "scenarios", "vm==model", "==expected"
    );
    for e in &entries {
        let b = BUILTINS.iter().find(|b| b.name == e.name).unwrap();
        let elf_bytes = elf::build(&h.text, &[], e.target);
        let prog = Prog::from_elf(format!("{}@{}", e.name, e.target), &elf_bytes, &loaders)?;
        // Plus the calls that must abort (`memcpy::faults()`): model and VM
        // must agree on them too, and the VM must report `sol_memcpy_`'s
        // overlap error.
        let faults = if e.name == "memcpy" {
            program_test::builtins::memcpy::faults()
        } else {
            vec![]
        };
        let calls = (b.scenarios)()
            .into_iter()
            .map(|sc| (sc, false))
            .chain(faults.into_iter().map(|sc| (sc, true)));
        let mut runs = Vec::new();
        for (sc, fault) in calls {
            if is_fixed(e.name, &sc.data) {
                continue;
            }
            let Some(c) = call_of(e.name, &sc.data)
                .map_err(|err| format!("{}/{}: {err}", e.name, sc.name))?
            else {
                continue;
            };
            let mut regs = [0u64; 11];
            regs[1..=c.args.len()].copy_from_slice(&c.args);
            regs[10] = generate::STACK_TOP_FRAME;
            let case = Case {
                name: format!("{}/{}", e.name, sc.name),
                note: String::new(),
                text: vec![],
                rodata: vec![],
                entry: e.target,
                cu: CU,
                regs,
                regions: regions_of(&c),
                full_mem: false,
                env: Default::default(),
            };
            let r = difftest::reference(&prog, &case);
            let mut check: Vec<(u64, u64)> = difftest::check_ranges(&prog, &case, &r.run);
            if let Some((_, want)) = &c.heap {
                check.push((heap_buf(), want.len() as u64));
            }
            let regions: Vec<Value> = case.regions[1..]
                .iter()
                .map(|g| {
                    json!({"vaddr": g.vaddr, "len": g.len, "writable": g.writable,
                       "data": hexser::encode(&g.data)})
                })
                .collect();
            let sc_json = json!({
                "args": c.args, "cu": CU, "regions": regions,
                "check": check.iter().map(|(a, n)| json!([a, n])).collect::<Vec<_>>(),
            });
            runs.push((case, c, r, sc_json, fault));
        }
        if runs.is_empty() {
            failures.push(format!("{}: no scenario to call directly", e.name));
            continue;
        }
        let input = Value::Array(runs.iter().map(|x| x.3.clone()).collect());
        let outs = sbpf_check(exe, &[e.name, "-"], Some(&input))?;
        if outs.len() != runs.len() {
            return Err(format!(
                "{}: sbpf-check gave {} outcomes for {} scenarios",
                e.name,
                outs.len(),
                runs.len()
            ));
        }
        let (mut agree, mut good) = (0, 0);
        for ((case, c, r, _, fault), m) in runs.iter().zip(&outs) {
            if m["entry"].as_u64() != Some(e.target) {
                failures.push(format!(
                    "{}: sbpf-check ran entry {}",
                    case.name, m["entry"]
                ));
                continue;
            }
            let diffs = difftest::compare(&prog, case, r, m);
            if diffs.is_empty() && r.problems.is_empty() {
                agree += 1;
            } else {
                failures.push(format!(
                    "{}: model vs VM: {}{:?}",
                    case.name,
                    diffs.join("; "),
                    r.problems
                ));
            }
            let result = if *fault {
                overlap_fault(&r.run.result, m)
            } else {
                expected(c, m, &r.run.mem[1])
            };
            match result {
                Ok(()) => good += 1,
                Err(err) => failures.push(format!("{}: not the expected result: {err}", case.name)),
            }
        }
        let first = outs.first().map_or(String::new(), |m| {
            format!(
                "{}: r0 {:#x}, {} CU",
                runs[0].0.name,
                m["regs"][0].as_u64().unwrap_or(0),
                CU - m["cu"].as_u64().unwrap_or(0)
            )
        });
        println!(
            "  {:<12} {:>6} {:>9} {:>10} {:>12}  {first}",
            e.name,
            e.target,
            runs.len(),
            agree,
            good
        );
    }
    if !failures.is_empty() {
        return Err(failures.join("\n"));
    }
    println!("extract --verify: OK");
    Ok(())
}

/// One builtin's row of `xtask cu-bounds`.
struct BoundRow {
    name: &'static str,
    status: &'static str,
    /// `(scenario, bound, direct CU, window baseline)`.
    runs: Vec<(String, u64, u64, u64)>,
}

/// `xtask cu-bounds`: each builtin's spec CU bound against what it costs.
///
/// For every non-`fixed_*` scenario of every builtin, the builtin is called
/// directly at its entry with the scenario's arguments and buffers (as in
/// `--verify`) by `cu-bound` (lean/CuBound.lean: `sbpf-check` plus the spec's
/// `cuBound`, evaluated at that call-entry state). That gives two numbers in
/// the same unit, the builtin's own instructions including its `exit` (plus
/// syscall costs): the bound, and the CU the call used. `--verify` checks the
/// latter equals `solana-sbpf`'s on these very calls.
///
/// The committed baseline (program-test/cu/<name>.txt) is the timed window:
/// the call plus the glue around it (argument loads, the `call`/`callx`
/// itself, result stores) minus `CALIBRATION`. `glue = window - direct` is
/// therefore a property of the harness wrapper, not of the builtin; it is
/// printed so that the baseline and the bound can be related, and it must be
/// non-negative.
///
/// Fails if any direct CU exceeds its bound, if a scenario has no baseline, if
/// glue is negative or not the same on every scenario of a builtin, if a run
/// does not exit, or if a builtin ends up with no checked scenario (so that
/// a builtin cannot pass vacuously). `status` is `proved` when
/// lean/proved.txt lists `<name>_verified`, `spec only` otherwise (the float
/// specs whose proofs are pending; `spec-check` checks their bounds against the
/// longest path).
pub fn cu_bounds(cu_dir: &Path, proved: &Path, exe: &Path) -> Result<(), String> {
    use program_test::registry::BUILTINS;
    let proved_txt =
        std::fs::read_to_string(proved).map_err(|e| format!("{}: {e}", proved.display()))?;
    let theorems: BTreeSet<String> = proved_txt
        .lines()
        .filter_map(|l| l.split('#').next()?.split_whitespace().nth(1))
        .map(|t| t.rsplit('.').next().unwrap_or(t).to_string())
        .collect();
    let info = sbpf_check(exe, &["--info"], None)?;
    let entries = info
        .first()
        .and_then(|i| i["entries"].as_object().cloned())
        .ok_or("cu-bound --info: no entries")?;
    let mut failures = Vec::new();
    let mut rows = Vec::new();
    let mut names: Vec<_> = BUILTINS.iter().collect();
    names.sort_by_key(|b| b.name);
    for b in names {
        let entry = entries[b.name]
            .as_u64()
            .ok_or_else(|| format!("{}: no entry in the generated files", b.name))?;
        let base = std::fs::read_to_string(cu_dir.join(format!("{}.txt", b.name)))
            .map_err(|e| format!("{}/{}.txt: {e}", cu_dir.display(), b.name))?;
        let base: BTreeMap<String, u64> = program_test::host::baseline::parse(&base)
            .map_err(|e| format!("{}/{}.txt: {e}", cu_dir.display(), b.name))?
            .into_iter()
            .collect();
        let mut names = Vec::new();
        let mut input = Vec::new();
        for sc in (b.scenarios)() {
            if is_fixed(b.name, &sc.data) {
                continue;
            }
            let Some(c) = call_of(b.name, &sc.data)
                .map_err(|err| format!("{}/{}: {err}", b.name, sc.name))?
            else {
                continue;
            };
            let regions: Vec<Value> = regions_of(&c)[1..]
                .iter()
                .map(|g| {
                    json!({"vaddr": g.vaddr, "len": g.len, "writable": g.writable,
                       "data": hexser::encode(&g.data)})
                })
                .collect();
            input.push(json!({"args": c.args, "cu": CU, "regions": regions}));
            names.push(sc.name.to_string());
        }
        let outs = sbpf_check(exe, &[b.name, "-"], Some(&Value::Array(input)))?;
        if outs.len() != names.len() {
            return Err(format!(
                "{}: cu-bound gave {} outcomes for {} scenarios",
                b.name,
                outs.len(),
                names.len()
            ));
        }
        let mut runs = Vec::new();
        for (sc, m) in names.into_iter().zip(&outs) {
            let id = format!("{}/{sc}", b.name);
            if m["entry"].as_u64() != Some(entry) || m["status"] != "exit" {
                failures.push(format!(
                    "{id}: entry {} status {} (expected entry {entry}, exit)",
                    m["entry"], m["status"]
                ));
                continue;
            }
            let Some(bound) = m["bound"].as_u64() else {
                failures.push(format!("{id}: no bound (is this the cu-bound executable?)"));
                continue;
            };
            let direct = CU - m["cu"].as_u64().unwrap_or(0);
            let Some(&window) = base.get(sc.as_str()) else {
                failures.push(format!("{id}: no baseline in {}.txt", b.name));
                continue;
            };
            if direct > bound {
                failures.push(format!("{id}: {direct} CU > bound {bound}"));
            }
            if window < direct {
                failures.push(format!(
                    "{id}: baseline {window} < the call alone ({direct}): the window and the direct call disagree"
                ));
            }
            runs.push((sc, bound, direct, window));
        }
        if runs.is_empty() {
            failures.push(format!(
                "{}: no scenario was checked against the bound (every one is fixed-length, \
                 MODE_SKIP or failed above)",
                b.name
            ));
        }
        // One glue value per wrapper: then every baseline is exactly the
        // builtin's own CU plus a constant, so `window <= bound + glue` too.
        let glue: BTreeSet<u64> = runs.iter().map(|r| r.3.saturating_sub(r.2)).collect();
        if glue.len() > 1 {
            failures.push(format!(
                "{}: glue (window - direct) varies across scenarios {glue:?}: the baselines and \
                 the direct calls do not measure the same thing",
                b.name
            ));
        }
        let proved = theorems.contains(&format!("{}_verified", b.name));
        rows.push(BoundRow {
            name: b.name,
            status: if proved { "proved" } else { "spec only" },
            runs,
        });
    }
    print_bounds(&rows);
    if !failures.is_empty() {
        return Err(failures.join("\n"));
    }
    println!("cu-bounds: OK (every scenario's CU is within its spec bound)");
    Ok(())
}

fn range(v: impl Iterator<Item = u64> + Clone) -> String {
    let (lo, hi) = (v.clone().min().unwrap_or(0), v.max().unwrap_or(0));
    if lo == hi {
        lo.to_string()
    } else {
        format!("{lo}..{hi}")
    }
}

fn print_bounds(rows: &[BoundRow]) {
    println!(
        "CU: `direct` = the builtin called at its entry (body incl. exit, = solana-sbpf by \
         `extract --verify`); `window` = program-test/cu baseline (direct + harness glue); \
         `bound` = spec cuBound at the same inputs."
    );
    println!(
        "{:<12} {:<10} {:>5}  {:>9}  {:>10}  {:>11}  {:>9}  {:>9}",
        "builtin", "status", "scen", "bound", "max direct", "max window", "glue", "min slack"
    );
    for r in rows {
        let it = r.runs.iter();
        println!(
            "{:<12} {:<10} {:>5}  {:>9}  {:>10}  {:>11}  {:>9}  {:>9}",
            r.name,
            r.status,
            r.runs.len(),
            range(it.clone().map(|x| x.1)),
            it.clone().map(|x| x.2).max().unwrap_or(0),
            it.clone().map(|x| x.3).max().unwrap_or(0),
            range(it.clone().map(|x| x.3.saturating_sub(x.2))),
            it.clone()
                .map(|x| x.1.saturating_sub(x.2))
                .min()
                .unwrap_or(0),
        );
    }
    // Input-dependent bounds: every scenario.
    for r in rows {
        if r.runs.iter().map(|x| x.1).collect::<BTreeSet<_>>().len() <= 1 {
            continue;
        }
        println!("\n{} ({}), per scenario:", r.name, r.status);
        println!(
            "  {:<16} {:>6} {:>7} {:>7} {:>6}",
            "scenario", "bound", "direct", "window", "slack"
        );
        for (sc, bound, direct, window) in &r.runs {
            println!(
                "  {sc:<16} {bound:>6} {direct:>7} {window:>7} {:>6}",
                bound.saturating_sub(*direct)
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VADDR: u64 = 0x1_0000_0000;
    const FP: u64 = 0x2_0000_1000;

    fn ins(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> [u8; 8] {
        let mut b = [0u8; 8];
        b[0] = opc;
        b[1] = dst | src << 4;
        b[2..4].copy_from_slice(&off.to_le_bytes());
        b[4..8].copy_from_slice(&imm.to_le_bytes());
        b
    }
    fn remaining() -> [u8; 8] {
        ins(0x85, 0, 0, 0, generate::SYS_REMAINING as i32)
    }
    fn text(slots: &[[u8; 8]]) -> Vec<u8> {
        slots.concat()
    }
    /// Trace entries for `pcs`, with `regs[k]` overriding registers before step k.
    fn trace(pcs: &[u64], regs: &[(usize, usize, u64)]) -> Vec<[u64; 12]> {
        let mut cur = [0u64; 12];
        cur[10] = FP;
        pcs.iter()
            .enumerate()
            .map(|(k, &pc)| {
                for &(at, r, v) in regs {
                    if at == k {
                        cur[r] = v;
                    }
                }
                cur[11] = pc;
                cur
            })
            .collect()
    }
    fn window(t: &[u8], tr: &[[u64; 12]]) -> Result<Option<WindowCall>, String> {
        timed_window(t, VADDR, &lddw_tails(t), tr)
    }

    #[test]
    fn call() {
        // 0 remaining, 1 call +1 -> 3, 2 remaining, 3 exit
        let t = text(&[
            remaining(),
            ins(0x85, 0, 1, 0, 1),
            remaining(),
            ins(0x95, 0, 0, 0, 0),
        ]);
        let c = window(&t, &trace(&[0, 1, 3, 2], &[])).unwrap().unwrap();
        assert_eq!((c.site, c.kind, c.target), (1, Kind::Call, 3));
    }

    #[test]
    fn no_call_and_two_calls() {
        let t = text(&[remaining(), remaining()]);
        assert_eq!(window(&t, &trace(&[0, 1], &[])).unwrap(), None);
        let t = text(&[
            remaining(),
            ins(0x85, 0, 1, 0, 2),
            ins(0x85, 0, 1, 0, 1),
            remaining(),
            ins(0x95, 0, 0, 0, 0),
        ]);
        let e = window(&t, &trace(&[0, 1, 4, 2, 4, 3], &[])).unwrap_err();
        assert!(e.contains("2 calls"), "{e}");
    }

    #[test]
    fn one_read_or_three() {
        let t = text(&[remaining(), remaining(), remaining()]);
        assert!(window(&t, &trace(&[0], &[])).is_err());
        assert!(window(&t, &trace(&[0, 1, 2], &[])).is_err());
    }

    #[test]
    fn target_inside_lddw() {
        // 0-1 lddw, 2 remaining, 3 call -> 1 (the lddw's second slot), 4 remaining, 5 exit
        let t = text(&[
            ins(0x18, 1, 0, 0, 5),
            ins(0, 0, 0, 0, 0),
            remaining(),
            ins(0x85, 0, 1, 0, -3),
            remaining(),
            ins(0x95, 0, 0, 0, 0),
        ]);
        // (the run is made up: the VM would fault at slot 1)
        let e = window(&t, &trace(&[2, 3, 1, 5, 4], &[])).unwrap_err();
        assert!(e.contains("not an instruction boundary"), "{e}");
    }

    /// 0-1 lddw r1, slot 7; 2 stxdw [r10-8], r1; 3 ldxdw r6, [r10-load_off];
    /// 4 remaining; 5 callx r6; 6 remaining; 7 exit
    fn callx_case(load_off: i16) -> Result<Option<WindowCall>, String> {
        let addr = VADDR + 8 * 7;
        let t = text(&[
            ins(0x18, 1, 0, 0, addr as u32 as i32),
            ins(0, 0, 0, 0, (addr >> 32) as i32),
            ins(0x7b, 10, 1, -8, 0),
            ins(0x79, 6, 10, -load_off, 0),
            remaining(),
            ins(0x8d, 6, 0, 0, 0),
            remaining(),
            ins(0x95, 0, 0, 0, 0),
        ]);
        window(
            &t,
            &trace(&[0, 2, 3, 4, 5, 7, 6], &[(1, 1, addr), (3, 6, addr)]),
        )
    }

    #[test]
    fn callx_through_a_stack_slot() {
        let c = callx_case(8).unwrap().unwrap();
        assert_eq!((c.site, c.kind, c.target), (5, Kind::Callx, 7));
        // Loaded from another slot: no store reaches it.
        let e = callx_case(16).unwrap_err();
        assert!(e.contains("no store"), "{e}");
    }

    fn mov(dst: u8, src: u8) -> [u8; 8] {
        ins(0xbf, dst, src, 0, 0)
    }
    fn stxdw(off: i16, src: u8) -> [u8; 8] {
        ins(0x7b, 10, src, off, 0)
    }
    fn ldxdw(dst: u8, base: u8, off: i16) -> [u8; 8] {
        ins(0x79, dst, base, off, 0)
    }

    /// 0-1 `lddw r1, lddw` (default: the target's address), then `body`
    /// (run straight through), then `remaining; callx r6; remaining; exit`,
    /// the `exit` being the target. Every register but r10 holds the target's
    /// address throughout, except as `regs` overrides (step index, register,
    /// value; steps count from the `lddw`).
    fn chain(
        body: &[[u8; 8]],
        lddw: Option<u64>,
        regs: &[(usize, usize, u64)],
    ) -> Result<Option<WindowCall>, String> {
        let m = body.len() as u64;
        let r = 2 + m;
        let target = r + 3;
        let addr = VADDR + 8 * target;
        let v = lddw.unwrap_or(addr);
        let mut slots = vec![
            ins(0x18, 1, 0, 0, v as u32 as i32),
            ins(0, 0, 0, 0, (v >> 32) as i32),
        ];
        slots.extend_from_slice(body);
        slots.extend([
            remaining(),
            ins(0x8d, 6, 0, 0, 0),
            remaining(),
            ins(0x95, 0, 0, 0, 0),
        ]);
        let mut pcs = vec![0];
        pcs.extend(2..r);
        pcs.extend([r, r + 1, target, r + 2]);
        let mut init: Vec<(usize, usize, u64)> = (0..10).map(|k| (0, k, addr)).collect();
        init.extend_from_slice(regs);
        window(&text(&slots), &trace(&pcs, &init))
    }

    #[test]
    fn callx_chains_accepted() {
        // stxdw, ldxdw, mov.
        let c = chain(&[stxdw(-8, 1), ldxdw(2, 10, -8), mov(6, 2)], None, &[])
            .unwrap()
            .unwrap();
        assert_eq!(c.kind, Kind::Callx);
        // Two slots (as `memset`'s window), with an unrelated store between.
        let c = chain(
            &[
                stxdw(-8, 1),
                ins(0x7b, 10, 3, -24, 0),
                ldxdw(2, 10, -8),
                stxdw(-16, 2),
                ldxdw(6, 10, -16),
            ],
            None,
            &[],
        );
        assert_eq!(c.unwrap().unwrap().kind, Kind::Callx);
    }

    #[test]
    fn callx_chains_rejected() {
        let err = |body: &[[u8; 8]], lddw, regs: &[(usize, usize, u64)], want: &str| {
            let e = chain(body, lddw, regs).unwrap_err();
            assert!(e.contains(want), "want {want:?}, got {e}");
        };
        // No stack slot: lddw straight into the callx register.
        err(&[mov(6, 1)], None, &[], "without a stack slot");
        // The lddw loads another address.
        err(
            &[stxdw(-8, 1), ldxdw(6, 10, -8)],
            Some(VADDR),
            &[],
            "not the target",
        );
        // The register is clobbered between the lddw and the store.
        err(
            &[ins(0xb7, 1, 0, 0, 5), stxdw(-8, 1), ldxdw(6, 10, -8)],
            None,
            &[],
            "opcode 0xb7",
        );
        err(
            &[ins(0x07, 1, 0, 0, 0), stxdw(-8, 1), ldxdw(6, 10, -8)],
            None,
            &[],
            "opcode 0x07",
        );
        // The slot is overwritten after the stxdw, fully or in part.
        err(
            &[stxdw(-8, 1), ins(0x7a, 10, 0, -8, 0), ldxdw(6, 10, -8)],
            None,
            &[],
            "not by an stxdw",
        );
        err(
            &[stxdw(-8, 1), ins(0x72, 10, 0, -3, 0), ldxdw(6, 10, -8)],
            None,
            &[],
            "not by an stxdw",
        );
        err(
            &[mov(3, 1), stxdw(-8, 1), stxdw(-8, 3), ldxdw(6, 10, -8)],
            None,
            &[(3, 3, 0)],
            "stores 0x0",
        );
        // ... or by a syscall's footprint (sol_memset_ over the slot).
        err(
            &[
                stxdw(-8, 1),
                ins(0x85, 0, 0, 0, generate::SYS_MEMSET as i32),
                ldxdw(6, 10, -8),
            ],
            None,
            &[(2, 1, FP - 8), (2, 3, 8)],
            "opcode 0x85",
        );
        // The value stored is not the target (the dynamic check).
        err(
            &[stxdw(-8, 1), ldxdw(6, 10, -8)],
            None,
            &[(1, 1, 0)],
            "stores 0x0",
        );
        // A load through another base register.
        err(
            &[stxdw(-8, 1), mov(3, 10), ldxdw(6, 3, -8)],
            None,
            &[],
            "opcode 0x79",
        );
        // A load from a slot nothing stored to.
        err(&[stxdw(-8, 1), ldxdw(6, 10, -16)], None, &[], "no store");
        // The callx register is clobbered after the load.
        err(
            &[stxdw(-8, 1), ldxdw(6, 10, -8), ins(0x47, 6, 0, 0, 0)],
            None,
            &[],
            "opcode 0x47",
        );
        // More than 8 stack hops.
        let mut long = vec![stxdw(-8, 1)];
        for k in 1..=9 {
            long.push(ldxdw(2, 10, -8 * k));
            long.push(stxdw(-8 * (k + 1), 2));
        }
        long.push(ldxdw(6, 10, -80));
        err(&long, None, &[], "more than 8");
    }

    /// A call between the lddw and the stxdw clobbers r1 (r0-r5).
    #[test]
    fn callx_chain_clobbered_by_a_call() {
        // 0-1 lddw r1; 2 call -> 7; 3 stxdw; 4 ldxdw r6; 5 remaining;
        // 6 callx r6; 7 remaining; 8 exit (also the callee of slot 2)
        let addr = VADDR + 8 * 8;
        let t = text(&[
            ins(0x18, 1, 0, 0, addr as u32 as i32),
            ins(0, 0, 0, 0, (addr >> 32) as i32),
            ins(0x85, 0, 1, 0, 5),
            stxdw(-8, 1),
            ldxdw(6, 10, -8),
            remaining(),
            ins(0x8d, 6, 0, 0, 0),
            remaining(),
            ins(0x95, 0, 0, 0, 0),
        ]);
        let init: Vec<_> = (0..10).map(|k| (0, k, addr)).collect();
        let e = window(&t, &trace(&[0, 2, 8, 3, 4, 5, 6, 8, 7], &init)).unwrap_err();
        assert!(e.contains("opcode 0x85"), "{e}");
    }

    #[test]
    fn identical_bodies_found() {
        // Two copies of `jeq r1, 0, +1; mov r0, 1; exit` (with a jump around a
        // call that is not followed), and a third that differs in one byte.
        let f = |v: i32| {
            vec![
                ins(0x15, 1, 0, 1, 0),
                ins(0xb7, 0, 0, 0, v),
                ins(0x95, 0, 0, 0, 0),
            ]
        };
        let t = text(&[f(1), f(1), f(2)].concat());
        assert_eq!(
            body(&t, 0).unwrap().into_iter().collect::<Vec<_>>(),
            vec![0, 1, 2]
        );
        let e = |name, target| Entry {
            name,
            target,
            kind: Kind::Call,
            sites: BTreeSet::new(),
            scenarios: 1,
            fixed: BTreeMap::new(),
        };
        let groups = identical_bodies(&t, &[e("a", 0), e("b", 3), e("c", 6)]);
        assert_eq!(groups, vec![vec!["a", "b"]]);
        // A jump out of the text has no body.
        assert_eq!(body(&text(&[ins(0x05, 0, 0, 5, 0)]), 0), None);
    }
    #[test]
    fn code_modules() {
        assert_eq!(code_module("fmod"), "Fmod");
        assert_eq!(code_module("fminimum_numf"), "FminimumNumf");
        // f at 0: `mov r2, 1; call +4 (g); lddw r3, 7; exit`, a slot it does not reach;
        // g at 6: `mov r0, 2; exit`.
        let f = vec![
            ins(0xb7, 2, 0, 0, 1),
            ins(0x85, 0, 1, 0, 4),
            ins(0x18, 3, 0, 0, 7),
            ins(0x00, 0, 0, 0, 0),
            ins(0x95, 0, 0, 0, 0),
            ins(0x95, 0, 0, 0, 0),
        ];
        let g = vec![ins(0xb7, 0, 0, 0, 2), ins(0x95, 0, 0, 0, 0)];
        let t = text(&[f, g].concat());
        let c = code_of(&t, 0).unwrap();
        // The slots the entry reaches (the second `exit` is not one), the call's `imm`
        // zeroed and recorded with its target.
        assert_eq!(c.slots, 5);
        assert_eq!(c.calls, vec![(1, 6)]);
        assert_eq!(&c.bytes[8..16], &ins(0x85, 0, 1, 0, 0));
        assert_eq!(&c.bytes[16..24], &t[16..24]);
        // Moving `g` changes `f`'s call but not `f`'s code.
        let mut moved = t.clone();
        moved[12..16].copy_from_slice(&5i32.to_le_bytes());
        assert_eq!(code_of(&moved, 0).unwrap().bytes, c.bytes);
        let e = Entry {
            name: "f",
            target: 0,
            kind: Kind::Call,
            sites: BTreeSet::new(),
            scenarios: 1,
            fixed: BTreeMap::new(),
        };
        let l = code_lean("f", &c, &[e]);
        assert!(l.contains("def f : Sbpf.Code where"));
        assert!(l.contains("len := 5"));
        assert!(l.contains("slot 1 calls a function that is not a builtin"));
    }
}
