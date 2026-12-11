//! A program's named assembly listing (`sbpf-linker --emit asm`, written next
//! to the `.so` by `scripts/sbpf-linker-asm.sh`), mapped onto its `.so`.
//!
//! The `.so` has no symbol table, so `verify-so` and `prove-so` find functions
//! from the code alone, and a libcall only by its likeness to the proved body.
//! The listing keeps every function's name. With it, both tools look each
//! libcall up by name instead, which is exact.
//!
//! # From the listing to slots
//!
//! `sbpf-linker` assembles the object LLVM emits: every section whose name
//! starts with `.text`, in the order the object lists them (the order the
//! listing first switches to them: `.text`, then the `.text.<name>` comdat
//! sections of `weak_odr` functions), each function where its label is. It then
//! drops the functions the entry does not reach (`sbpf-analyze`'s
//! `remove_dead_functions`). [`layout`] does the same: sections in order of
//! first appearance, the functions reachable from `entrypoint` through `call`s
//! and `lddw`s of their names, one slot per instruction and two per `lddw`
//! (`... ll`).
//!
//! # Checked against the `.so`
//!
//! The listing is a second link of the same inputs, so it is evidence about the
//! `.so` only once checked. [`layout`] fails unless the reachable functions fill
//! the text exactly, `entrypoint` is the ELF entry, and every instruction of the
//! listing agrees with the slot it maps to: each `exit` is an `exit`, each
//! `call <name>` an internal call landing on that function's start, each
//! `call <hash>` that syscall, each `goto`/`if ... goto` a jump of that kind
//! landing on its label, each `lddw` of a function its address, and every other
//! instruction none of these. A stale listing, one of another build, or a
//! linker that rewrote code (`sbpf-linker` may insert instructions when it fixes
//! ALU32 extension) is an error, never a silent mismatch.

use std::collections::{BTreeMap, BTreeSet};

/// The control-flow role of one instruction of the listing.
#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    Exit,
    /// `call <name>`: an internal call.
    Call(String),
    /// `call <number>`: a syscall, by its hash.
    Syscall(u32),
    Callx,
    /// `goto <label>`.
    Goto(String),
    /// `if ... goto <label>`.
    Jump(String),
    /// `rN = <value> ll`, two slots; the symbol if the value is one.
    Lddw(Option<String>),
    Other,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Insn {
    pub op: Op,
    /// 1-based line in the listing.
    pub line: usize,
    /// Slot offset from the function's start.
    pub at: u64,
}

/// One function of the listing: its labels (several when aliases share a body),
/// instructions and local labels.
#[derive(Clone, Debug, PartialEq)]
pub struct Func {
    pub names: Vec<String>,
    pub section: String,
    pub insns: Vec<Insn>,
    /// Local labels (`.LBB3_2`) and their slot offsets.
    pub labels: BTreeMap<String, u64>,
    pub slots: u64,
}

/// The functions of the listing, in `.so` order (sections by first appearance).
#[derive(Debug)]
pub struct Listing {
    pub funcs: Vec<Func>,
}

fn is_text(section: &str) -> bool {
    section.starts_with(".text")
}

fn op_of(t: &str) -> Op {
    let t = t.trim();
    if t == "exit" {
        return Op::Exit;
    }
    if t.starts_with("callx ") {
        return Op::Callx;
    }
    if let Some(r) = t.strip_prefix("call ") {
        let r = r.trim();
        return match r.parse::<i64>() {
            Ok(v) => Op::Syscall(v as u32),
            Err(_) => Op::Call(r.to_string()),
        };
    }
    if let Some(r) = t.strip_prefix("goto ") {
        return Op::Goto(r.trim().to_string());
    }
    if t.starts_with("if ") {
        if let Some((_, l)) = t.rsplit_once(" goto ") {
            return Op::Jump(l.trim().to_string());
        }
    }
    if let Some(r) = t.strip_suffix(" ll") {
        let v = r.split_once('=').map_or("", |(_, v)| v).trim();
        let sym = (v.parse::<i64>().is_err() && v.parse::<u64>().is_err()).then(|| v.to_string());
        return Op::Lddw(sym);
    }
    Op::Other
}

/// Parse a listing.
pub fn parse(asm: &str) -> Result<Listing, String> {
    let mut order: Vec<String> = Vec::new();
    let mut by_section: BTreeMap<String, Vec<Func>> = BTreeMap::new();
    let mut section = String::new();
    for (k, raw) in asm.lines().enumerate() {
        let line = k + 1;
        let code = raw.split('#').next().unwrap_or_default().trim_end();
        if code.trim().is_empty() {
            continue;
        }
        let indented = code.starts_with(['\t', ' ']);
        let t = code.trim();
        if indented && t.starts_with('.') {
            let d = t.split_whitespace().next().unwrap_or_default();
            let new = match d {
                ".text" | ".data" | ".bss" | ".rodata" => Some(d.to_string()),
                ".section" => Some(
                    t[".section".len()..]
                        .split(',')
                        .next()
                        .unwrap_or_default()
                        .trim()
                        .trim_matches('"')
                        .to_string(),
                ),
                ".pushsection" | ".popsection" | ".previous" | ".subsection" => {
                    return Err(format!("listing line {line}: `{d}` is not supported"))
                }
                _ => None,
            };
            if let Some(s) = new {
                if is_text(&s) && !order.contains(&s) {
                    order.push(s.clone());
                }
                section = s;
            }
            continue;
        }
        if !indented {
            let Some(name) = t.strip_suffix(':') else {
                return Err(format!("listing line {line}: not a label: `{t}`"));
            };
            if !is_text(&section) {
                continue;
            }
            let fs = by_section.entry(section.clone()).or_default();
            if name.starts_with(".L") {
                let f = fs.last_mut().ok_or(format!(
                    "listing line {line}: label {name} before any function"
                ))?;
                f.labels.insert(name.to_string(), f.slots);
            } else if let Some(f) = fs.last_mut().filter(|f| f.insns.is_empty()) {
                f.names.push(name.to_string());
            } else {
                fs.push(Func {
                    names: vec![name.to_string()],
                    section: section.clone(),
                    insns: Vec::new(),
                    labels: BTreeMap::new(),
                    slots: 0,
                });
            }
            continue;
        }
        if !is_text(&section) {
            return Err(format!(
                "listing line {line}: an instruction outside .text: `{t}`"
            ));
        }
        let f = by_section
            .get_mut(&section)
            .and_then(|fs| fs.last_mut())
            .ok_or(format!(
                "listing line {line}: an instruction before any function"
            ))?;
        let op = op_of(t);
        let at = f.slots;
        f.slots += if matches!(op, Op::Lddw(_)) { 2 } else { 1 };
        f.insns.push(Insn { op, line, at });
    }
    let funcs: Vec<Func> = order
        .iter()
        .flat_map(|s| by_section.remove(s).unwrap_or_default())
        .collect();
    let mut seen = BTreeSet::new();
    for n in funcs.iter().flat_map(|f| &f.names) {
        if !seen.insert(n.as_str()) {
            return Err(format!("listing: function {n} is defined twice"));
        }
    }
    Ok(Listing { funcs })
}

/// The listing's functions placed in the `.so`.
#[derive(Debug)]
pub struct Layout {
    /// Each function in the `.so`: (index into `Listing::funcs`, start slot).
    pub placed: Vec<(usize, u64)>,
    /// Start slot of every name (aliases included) in the `.so`.
    pub start: BTreeMap<String, u64>,
    /// Names in the listing that the entry does not reach (not in the `.so`).
    pub dropped: BTreeSet<String>,
}

impl Layout {
    /// The name of the function starting at `slot` (its first label).
    pub fn name_at<'a>(&self, l: &'a Listing, slot: u64) -> Option<&'a str> {
        self.placed
            .iter()
            .find(|p| p.1 == slot)
            .map(|p| l.funcs[p.0].names[0].as_str())
    }
}

/// The syscall hash of a name (murmur3, 32 bits, seed 0), as `sbpf-linker`
/// binds a call to a function the program does not define.
pub fn murmur3_32(name: &str) -> u32 {
    let mix = |k: u32| {
        k.wrapping_mul(0xcc9e_2d51)
            .rotate_left(15)
            .wrapping_mul(0x1b87_3593)
    };
    let b = name.as_bytes();
    let mut h = 0u32;
    let (chunks, t) = b.as_chunks::<4>();
    for c in chunks {
        h ^= mix(u32::from_le_bytes(*c));
        h = h.rotate_left(13).wrapping_mul(5).wrapping_add(0xe654_6b64);
    }
    if !t.is_empty() {
        let k = t.iter().rev().fold(0u32, |k, &x| (k << 8) | x as u32);
        h ^= mix(k);
    }
    h ^= b.len() as u32;
    h ^= h >> 16;
    h = h.wrapping_mul(0x85eb_ca6b);
    h ^= h >> 13;
    h = h.wrapping_mul(0xc2b2_ae35);
    h ^ (h >> 16)
}

/// The syscall a `call <name>` to a function outside the listing becomes:
/// `sbpf-linker` binds `__bpf_trap` (LLVM's `llvm.trap`) to `abort`.
fn external_syscall(name: &str) -> u32 {
    murmur3_32(if name == "__bpf_trap" { "abort" } else { name })
}

fn slot(text: &[u8], pc: u64) -> [u8; 8] {
    text.get(8 * pc as usize..8 * pc as usize + 8)
        .map(|s| s.try_into().unwrap())
        .unwrap_or([0; 8])
}

fn hex8(i: [u8; 8]) -> String {
    i.iter().map(|b| format!("{b:02x}")).collect()
}

/// Place the listing's functions in the `.so`'s text (module doc) and check
/// every instruction against it.
pub fn layout(l: &Listing, text: &[u8], vaddr: u64, entry: u64) -> Result<Layout, String> {
    let index: BTreeMap<&str, usize> = l
        .funcs
        .iter()
        .enumerate()
        .flat_map(|(k, f)| f.names.iter().map(move |n| (n.as_str(), k)))
        .collect();
    let root = *index
        .get("entrypoint")
        .ok_or("listing: no `entrypoint` function")?;
    let mut reach = BTreeSet::new();
    let mut todo = vec![root];
    while let Some(k) = todo.pop() {
        if !reach.insert(k) {
            continue;
        }
        for i in &l.funcs[k].insns {
            let r = match &i.op {
                Op::Call(n) | Op::Lddw(Some(n)) | Op::Goto(n) | Op::Jump(n) => n,
                _ => continue,
            };
            if let Some(&c) = index.get(r.as_str()) {
                todo.push(c);
            }
        }
    }
    let mut placed = Vec::new();
    let mut start = BTreeMap::new();
    let mut pos = 0u64;
    for (k, f) in l.funcs.iter().enumerate() {
        if reach.contains(&k) {
            placed.push((k, pos));
            for n in &f.names {
                start.insert(n.clone(), pos);
            }
            pos += f.slots;
        }
    }
    let n = (text.len() / 8) as u64;
    if pos != n {
        return Err(format!(
            "the listing's reachable functions take {pos} slots, the .so's text {n}: not the \
             listing of this .so (or sbpf-linker rewrote code)"
        ));
    }
    if start["entrypoint"] != entry {
        return Err(format!(
            "the listing puts entrypoint at slot {}, the .so's entry is slot {entry}",
            start["entrypoint"]
        ));
    }
    for &(k, s) in &placed {
        let f = &l.funcs[k];
        for i in &f.insns {
            let pc = s + i.at;
            let b = slot(text, pc);
            let target = pc as i64 + 1 + i16::from_le_bytes([b[2], b[3]]) as i64;
            let call_target =
                pc as i64 + 1 + i32::from_le_bytes(b[4..8].try_into().unwrap()) as i64;
            let label = |name: &str| -> Result<i64, String> {
                f.labels
                    .get(name)
                    .map(|o| (s + o) as i64)
                    .or_else(|| start.get(name).map(|&x| x as i64))
                    .ok_or(format!("listing line {}: no label {name}", i.line))
            };
            let ok = match &i.op {
                Op::Exit => b[0] == 0x95,
                Op::Call(name) => match start.get(name) {
                    Some(&to) => b[0] == 0x85 && b[1] >> 4 == 1 && call_target == to as i64,
                    // Not defined: a syscall by name.
                    None => {
                        b[0] == 0x85
                            && b[1] >> 4 == 0
                            && u32::from_le_bytes(b[4..8].try_into().unwrap())
                                == external_syscall(name)
                    }
                },
                Op::Syscall(h) => {
                    b[0] == 0x85
                        && b[1] >> 4 == 0
                        && u32::from_le_bytes(b[4..8].try_into().unwrap()) == *h
                }
                Op::Callx => b[0] == 0x8d,
                Op::Goto(lb) => b[0] == 0x05 && target == label(lb)?,
                Op::Jump(lb) => {
                    !matches!(b[0], 0x05 | 0x85 | 0x8d | 0x95)
                        && matches!(b[0] & 7, 5 | 6)
                        && target == label(lb)?
                }
                Op::Lddw(sym) => {
                    let hi = slot(text, pc + 1);
                    let v = (u32::from_le_bytes(hi[4..8].try_into().unwrap()) as u64) << 32
                        | u32::from_le_bytes(b[4..8].try_into().unwrap()) as u64;
                    b[0] == 0x18
                        && sym
                            .as_ref()
                            .and_then(|n| start.get(n))
                            .is_none_or(|&to| v == vaddr + 8 * to)
                }
                Op::Other => !matches!(b[0], 0x05 | 0x18 | 0x85 | 0x8d | 0x95) && b[0] & 7 != 5,
            };
            if !ok {
                return Err(format!(
                    "listing line {} ({} +{}): {:?} does not match slot {pc} ({}): not the \
                     listing of this .so",
                    i.line,
                    f.names[0],
                    i.at,
                    i.op,
                    hex8(b)
                ));
            }
        }
    }
    let dropped = l
        .funcs
        .iter()
        .enumerate()
        .filter(|(k, _)| !reach.contains(k))
        .flat_map(|(_, f)| f.names.iter().cloned())
        .collect();
    Ok(Layout {
        placed,
        start,
        dropped,
    })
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
    const V: u64 = 0x1_0000_0000;

    /// `entrypoint` (in .text) calls `memcpy` (a comdat section, listed between
    /// two .text parts) and loads `helper`'s address; `unused` is dropped.
    const ASM: &str = "\t.text
\t.globl\tentrypoint
entrypoint:
\tr1 = helper ll
\tcall memcpy
\tif r0 == 0 goto .LBB0_2
\tr0 = 1
.LBB0_2:
\texit
.Lfunc_end0:
\t.section\t.text.memcpy,\"axG\",@progbits,memcpy,comdat
\t.weak\tmemcpy
memcpy:
alias:
\tcall 1904002211
\tgoto .LBB1_1
.LBB1_1:
\texit
\t.text
unused:
\tcall memcpy
\texit
helper:
\tr0 = 7 # a comment
\texit
\t.section\t.rodata,\"a\",@progbits
anon.1:
\t.ascii\t\"x\"
";

    /// The .so of ASM: entrypoint 0..5, helper 6..7, memcpy 8..10.
    fn so() -> Vec<u8> {
        let h = V + 8 * 6;
        [
            ins(0x18, 1, 0, h as u32 as i32),
            ins(0, 0, 0, (h >> 32) as i32),
            ins(0x85, 0x10, 0, 5), // call 8
            ins(0x15, 0, 1, 0),    // if r0 == 0 goto 5
            ins(0xb7, 0, 0, 1),
            EXIT,
            ins(0xb7, 0, 0, 7),
            EXIT,
            ins(0x85, 0, 0, 1904002211u32 as i32),
            ins(0x05, 0, 0, 0),
            EXIT,
        ]
        .concat()
    }

    #[test]
    fn parses_sections_aliases_and_slots() {
        let l = parse(ASM).unwrap();
        let names: Vec<&str> = l.funcs.iter().map(|f| f.names[0].as_str()).collect();
        assert_eq!(names, ["entrypoint", "unused", "helper", "memcpy"]);
        assert_eq!(l.funcs[3].names, ["memcpy", "alias"]);
        assert_eq!(l.funcs[0].slots, 6);
        assert_eq!(l.funcs[0].labels[".LBB0_2"], 5);
        assert_eq!(l.funcs[0].insns[1].at, 2);
        assert_eq!(l.funcs[0].insns[0].op, Op::Lddw(Some("helper".into())));
        assert_eq!(l.funcs[3].insns[0].op, Op::Syscall(1904002211));
        assert_eq!(l.funcs[2].insns[0].op, Op::Other);
    }

    #[test]
    fn layout_maps_and_checks() {
        let l = parse(ASM).unwrap();
        let lay = layout(&l, &so(), V, 0).unwrap();
        assert_eq!(lay.start["entrypoint"], 0);
        assert_eq!(lay.start["helper"], 6);
        assert_eq!(lay.start["memcpy"], 8);
        assert_eq!(lay.start["alias"], 8);
        assert_eq!(lay.dropped, BTreeSet::from(["unused".to_string()]));
        assert_eq!(lay.name_at(&l, 8), Some("memcpy"));
    }

    #[test]
    fn layout_rejects_a_mismatch() {
        let l = parse(ASM).unwrap();
        let good = so();
        // Each class of check: a wrong call target, syscall, conditional jump
        // target, lddw address, an exit that is not one, a goto target, a jump
        // where the listing has none, extra slots, a wrong entry.
        let mut cases: Vec<(Vec<u8>, u64)> = Vec::new();
        let mut put = |pc: usize, i: [u8; 8]| {
            let mut t = good.clone();
            t[8 * pc..8 * pc + 8].copy_from_slice(&i);
            cases.push((t, 0));
        };
        put(2, ins(0x85, 0x10, 0, 4));
        put(8, ins(0x85, 0, 0, 7));
        put(3, ins(0x15, 0, 2, 0));
        put(0, ins(0x18, 1, 0, 0));
        put(7, ins(0xb7, 0, 0, 0));
        put(9, ins(0x05, 0, 1, 0));
        put(4, ins(0x05, 0, 0, 0));
        let mut longer = good.clone();
        longer.extend(EXIT);
        cases.push((longer, 0));
        cases.push((good.clone(), 6));
        for (k, (t, e)) in cases.iter().enumerate() {
            assert!(layout(&l, t, V, *e).is_err(), "case {k}");
        }
        assert!(layout(&l, &good, V, 0).is_ok());
    }

    #[test]
    fn syscall_hashes() {
        assert_eq!(murmur3_32("sol_memcpy_"), 1904002211);
        assert_eq!(murmur3_32("abort"), 3069975057);
        assert_eq!(murmur3_32("sol_log_"), 544561597);
        assert_eq!(external_syscall("__bpf_trap"), 3069975057);
        // A call to an undefined function is that syscall in the .so.
        let l = parse("\t.text\nentrypoint:\n\tcall __bpf_trap\n\texit\n").unwrap();
        let t = [ins(0x85, 0, 0, 3069975057u32 as i32), EXIT].concat();
        assert!(layout(&l, &t, V, 0).is_ok());
        let t = [ins(0x85, 0, 0, 4193229446u32 as i32), EXIT].concat();
        assert!(layout(&l, &t, V, 0).is_err());
    }

    #[test]
    fn rejects_bad_listings() {
        assert!(parse("\t.text\nf:\n\texit\nf:\n\texit\n").is_err());
        assert!(parse("\t.text\n\texit\n").is_err());
        assert!(parse("\t.text\nf:\n\t.pushsection .x\n").is_err());
        let l = parse("\t.text\nf:\n\texit\n").unwrap();
        assert!(layout(&l, &EXIT, V, 0).unwrap_err().contains("entrypoint"));
    }
}
