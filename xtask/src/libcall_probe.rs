//! `libcall-probe`: the libcall list (`docs/libcalls.md`) is every libcall the
//! canonical toolchain emits, and only those.
//!
//! `libcall-probe/` is a crate of probes, one per primitive integer, float and
//! memory operation, built for sBPF v3 with the canonical toolchain (`make
//! libcall-probe`). Its linker, `scripts/libcall-probe-link.sh`, writes the
//! assembly of the final module instead of a `.so`, and dumps the final IR. A
//! libcall here is a symbol that Rust code calls and that is not Rust code
//! itself: the target of a `call` in the assembly (codegen libcalls such as
//! `__adddf3`, and `memcpy` from the `llvm.mem*` intrinsics), or of a `call` in
//! the IR (calls such as `memcmp` and `cbrt` that upstream `compiler_builtins`
//! resolves), whose caller is Rust code outside `compiler_builtins`. Calls made
//! inside upstream implementations (e.g. `cbrt`'s own `__adddf3`, or its
//! `__bpf_trap`) are theirs, not the program's.
//!
//! The check fails on a symbol emitted but not listed, and on one listed but no
//! longer emitted, unless the list marks it `(not emitted)` (exports kept for
//! other toolchains, such as `bcmp`); a marked symbol that is emitted fails too.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use crate::libcalls;

/// The probe's assembly, relative to the repository root (written by
/// `scripts/libcall-probe-link.sh` where rustc expects the `.so`).
pub const ASM: &str = "libcall-probe/target/bpfel-unknown-none/release/liblibcall_probe.so";

/// The probe's final IR module, relative to the repository root.
pub const IR: &str = "libcall-probe/target/probe-ir/post-opt.ll";

/// A Rust-mangled symbol (legacy `_ZN` or v0 `_R`).
fn is_rust(sym: &str) -> bool {
    sym.starts_with("_ZN") || sym.starts_with("_R")
}

/// Whether calls made by `caller` count: Rust code outside `compiler_builtins`,
/// and the probe's `entrypoint`. Unmangled callers are libcall implementations
/// (upstream `memcmp`, `cbrt`, ...).
fn counts(caller: &str) -> bool {
    caller == "entrypoint" || (is_rust(caller) && !caller.contains("compiler_builtins"))
}

/// Whether `callee` is a libcall: neither Rust code, an LLVM intrinsic, nor a
/// probe.
fn is_libcall(callee: &str) -> bool {
    !callee.is_empty()
        && !is_rust(callee)
        && !callee.starts_with("llvm.")
        && !callee.starts_with('.')
        && callee != "entrypoint"
}

/// The `call X` targets in the functions of an sBPF assembly listing whose
/// caller counts (see `counts`). A function starts at a label in column 0 that
/// is not a local `.L` label.
pub fn asm_calls(asm: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut caller = "";
    for line in asm.lines() {
        if let Some(label) = line.strip_suffix(':') {
            if !label.starts_with(['.', ' ', '\t']) {
                caller = label;
            }
            continue;
        }
        let mut words = line.split_whitespace();
        if words.next() == Some("call") {
            if let Some(callee) = words.next() {
                if counts(caller) && is_libcall(callee) {
                    out.insert(callee.to_string());
                }
            }
        }
    }
    out
}

/// The direct callees (`call ... @X(`) in the `define`d functions of an LLVM IR
/// module whose caller counts (see `counts`).
pub fn ir_calls(ir: &str) -> BTreeSet<String> {
    let ident = |s: &str| -> String {
        s.chars()
            .take_while(|c| c.is_alphanumeric() || matches!(c, '_' | '.' | '$'))
            .collect()
    };
    let mut out = BTreeSet::new();
    let mut caller = String::new();
    for line in ir.lines() {
        if line.starts_with("define ") {
            caller = line
                .split_once('@')
                .map_or(String::new(), |(_, r)| ident(r));
            continue;
        }
        if line.starts_with('}') {
            caller.clear();
            continue;
        }
        // `call <type> @callee(`; an `@` after a `%` is an argument of an
        // indirect call.
        let Some((_, after)) = line.split_once("call ") else {
            continue;
        };
        let Some((before, callee)) = after.split_once('@') else {
            continue;
        };
        if before.contains('%') || before.contains('"') {
            continue;
        }
        let callee = ident(callee);
        if counts(&caller) && is_libcall(&callee) {
            out.insert(callee);
        }
    }
    out
}

/// The number of the probe crate's functions (`libcall_probe::...`) defined in
/// the IR: one per probe at the default opt-level.
pub fn probe_count(ir: &str) -> usize {
    ir.lines()
        .filter(|l| l.starts_with("define ") && l.contains("13libcall_probe"))
        .count()
}

/// The differences between the emitted libcalls and the list, one line each.
/// Names are compared without their leading `__`, as in `libcalls::list`.
pub fn problems(
    emitted: &BTreeSet<String>,
    list: &[(String, bool)],
    not_emitted: &BTreeSet<String>,
) -> Vec<String> {
    let list_md = libcalls::LIST;
    let symbol: BTreeMap<String, &String> = emitted
        .iter()
        .map(|s| (s.trim_start_matches("__").to_string(), s))
        .collect();
    let emitted: BTreeSet<String> = symbol.keys().cloned().collect();
    let listed: BTreeSet<String> = list.iter().map(|e| e.0.clone()).collect();
    let mut p = Vec::new();
    for n in emitted.difference(&listed) {
        p.push(format!(
            "{}: emitted by the probe but not listed in {list_md}",
            symbol[n]
        ));
    }
    for n in listed.difference(&emitted) {
        if !not_emitted.contains(n) {
            p.push(format!(
                "{n}: listed in {list_md} but no longer emitted by the probe (remove it, or mark it `(not emitted)` if src/ still exports it)"
            ));
        }
    }
    for n in not_emitted.intersection(&emitted) {
        p.push(format!(
            "{n}: marked `(not emitted)` in {list_md} but emitted by the probe"
        ));
    }
    p
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| {
        format!(
            "{}: {e} (build the probe first: make libcall-probe)",
            path.display()
        )
    })
}

/// Whether the check passed (`Err`: the check could not run).
pub fn check_main(root: &Path) -> Result<bool, String> {
    let asm = read(&root.join(ASM))?;
    let ir = read(&root.join(IR))?;
    let probes = probe_count(&ir);
    if probes == 0 || !asm.contains("entrypoint:") {
        return Err(format!(
            "{ASM} and {IR} have no probes: not the libcall probe's output"
        ));
    }
    let mut emitted = asm_calls(&asm);
    emitted.extend(ir_calls(&ir));
    let text = read(&root.join(libcalls::LIST))?;
    let list = libcalls::list(&text);
    let not_emitted = libcalls::not_emitted(&text);
    let p = problems(&emitted, &list, &not_emitted);
    for l in &p {
        eprintln!("{l}");
    }
    if p.is_empty() {
        println!(
            "{} libcalls emitted by the probe ({probes} functions), all listed in {}; {} listed as not emitted",
            emitted.len(),
            libcalls::LIST,
            not_emitted.len()
        );
        return Ok(true);
    }
    eprintln!(
        "the toolchain's libcalls differ from {}: update the list (see CONTRIBUTING.md, \"The libcall list\")",
        libcalls::LIST
    );
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(xs: &[&str]) -> BTreeSet<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn asm_calls_of_rust_callers() {
        let asm = "\t.text\nentrypoint:\n\tcall __adddf3\n\texit\n\
                   _RNvNtCsX_13libcall_probe3mem4copy:\n\tcall memcpy\n.LBB0_1:\n\tcall __multi3\n\
                   \tcall _RNvNtNtCsY_4core3num8int_sqrt\n\
                   _ZN17compiler_builtins3mem6helper17h0E:\n\tcall __bpf_trap\n\
                   cbrt:\n\tcall __muldf3\n\tcall __bpf_trap\n";
        assert_eq!(asm_calls(asm), set(&["__adddf3", "memcpy", "__multi3"]));
    }

    #[test]
    fn ir_calls_of_rust_callers() {
        let ir = "declare double @cbrt(double)\n\
                  define internal void @_RNvCsX_13libcall_probe4cbrt() {\n\
                  \x20 %1 = call fastcc noundef double @cbrt(double %0)\n\
                  \x20 call void @llvm.memcpy.p0.p0.i64(ptr @g, ptr %2, i64 8)\n\
                  \x20 call void %fp(ptr @not_a_callee)\n\
                  \x20 %r = tail call i32 @memcmp(ptr %a, ptr %b, i64 %n)\n\
                  \x20 call void asm sideeffect \"\", \"r,~{memory}\"(ptr %3)\n\
                  }\n\
                  define internal fastcc double @cbrt(double %x) {\n\
                  \x20 %1 = call double @fdim(double %x, double %x)\n\
                  }\n";
        assert_eq!(ir_calls(ir), set(&["cbrt", "memcmp"]));
        assert_eq!(probe_count(ir), 1);
    }

    #[test]
    fn problems_both_ways() {
        let list =
            libcalls::list("- [x] `__adddf3`\n- [ ] `cbrt`\n- [x] `bcmp` (not emitted): x\n");
        let ne = set(&["bcmp"]);
        assert!(problems(&set(&["__adddf3", "cbrt"]), &list, &ne).is_empty());
        // emitted but not listed
        assert_eq!(
            problems(&set(&["__adddf3", "cbrt", "__divsf3"]), &list, &ne).len(),
            1
        );
        // listed but not emitted
        assert_eq!(problems(&set(&["__adddf3"]), &list, &ne).len(), 1);
        // marked not emitted but emitted
        assert_eq!(
            problems(&set(&["__adddf3", "cbrt", "bcmp"]), &list, &ne).len(),
            1
        );
    }
}
