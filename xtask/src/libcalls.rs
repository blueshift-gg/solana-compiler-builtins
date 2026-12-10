//! `libcall-check`: every libcall the library exports is proved against its bytecode.
//!
//! The chain from a `#[no_mangle]` function in `src/` to a kernel-checked theorem
//! about its compiled bytes has three links that the other checks do not tie:
//!
//! 1. every exported function (`no_mangle` in `src/`, `__` stripped) is a
//!    `program-test` registry builtin, and every builtin is an export. `make extract`
//!    (fresh in CI) then gives each builtin its entry slot in the harness `.so`;
//! 2. every builtin has a `specOf` arm in `lean/CuBound.lean`,
//!    `| "x" => some ⟨_, _, x_verified, x_correct⟩`, whose `SpecOf name` type makes the
//!    first theorem a `Verified` at `Builtins.Generated.entry name` for the semantics at
//!    the harness bound, and the second the `Correct` (build-independent) statement of
//!    the same semantics (`lean/Builtins/Correct.lean`). `cu-bound` itself fails on a
//!    builtin of the extraction without an arm;
//! 3. both theorems are listed in `lean/proved.txt`, so `scripts/lean-check.sh` rejects
//!    a `sorry` in them or an axiom beyond propext, Classical.choice and Quot.sound.
//!    Unlisted theorems may use `sorry`, so without this link a new libcall would
//!    pass CI with an unproved spec.
//!
//! It also keeps `docs/libcalls.md`, the list of every libcall the toolchain can emit,
//! in step: its checked boxes must be exactly the exports.
//!
//! Link 3 is an error only with `LEAN_REQUIRE_PROVED` (CI sets it for master and for
//! PRs into master, as for `lean-check.sh`); elsewhere a builtin may carry a pending
//! spec (CONTRIBUTING.md, "Proofs that lag"), which is reported but passes.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use crate::proved;

/// The `specOf` table of `lean/CuBound.lean`, relative to the repository root.
pub const CU_BOUND: &str = "lean/CuBound.lean";

/// The libcall list, relative to the repository root.
pub const LIST: &str = "docs/libcalls.md";

/// An entry `- [x] `sym`...` or `- [ ] `sym`...` of the libcall list: the symbol
/// with the leading `__` stripped, whether it is checked, and the text after the
/// symbol.
fn entry(line: &str) -> Option<(String, bool, &str)> {
    let (done, rest) = if let Some(r) = line.strip_prefix("- [x] `") {
        (true, r)
    } else {
        (false, line.strip_prefix("- [ ] `")?)
    };
    let (sym, after) = rest.split_once('`')?;
    Some((sym.trim_start_matches("__").to_string(), done, after))
}

/// The `- [x] `sym`` (true) and `- [ ] `sym`` (false) entries of the libcall list,
/// with the leading `__` stripped.
pub fn list(text: &str) -> Vec<(String, bool)> {
    text.lines()
        .filter_map(entry)
        .map(|(sym, done, _)| (sym, done))
        .collect()
}

/// The entries marked `(not emitted)` right after the symbol
/// (`- [x] `bcmp` (not emitted): ...`): exported, but the canonical toolchain
/// never calls them (`libcall-probe` checks both ways), leading `__` stripped.
pub fn not_emitted(text: &str) -> BTreeSet<String> {
    text.lines()
        .filter_map(entry)
        .filter(|(_, _, after)| after.starts_with(" (not emitted)"))
        .map(|(sym, _, _)| sym)
        .collect()
}

/// Problems with the libcall list: a symbol listed twice, or a checked set that is
/// not the exported set.
pub fn list_problems(list: &[(String, bool)], exported: &BTreeSet<String>) -> Vec<String> {
    let mut p = Vec::new();
    let mut seen = BTreeSet::new();
    for (n, _) in list {
        if !seen.insert(n) {
            p.push(format!("{n}: listed twice in {LIST}"));
        }
    }
    let checked: BTreeSet<String> = list.iter().filter(|e| e.1).map(|e| e.0.clone()).collect();
    for n in exported.difference(&checked) {
        p.push(format!("{n}: exported but not a checked box in {LIST}"));
    }
    for n in checked.difference(exported) {
        p.push(format!(
            "{n}: a checked box in {LIST} that src/ does not export"
        ));
    }
    p
}

/// The exported functions of a Rust source: the `fn` that follows each attribute
/// line mentioning `no_mangle`, with its name (leading `__` stripped) and whether
/// its attributes (the `#[...]` and `///` lines just above it) include
/// `inline(never)`.
pub fn exports(src: &str) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    let (mut pending, mut never) = (false, false);
    for line in src.lines() {
        let t = line.trim_start();
        if t.starts_with("//") {
            continue;
        }
        if t.starts_with("#[") {
            pending |= t.contains("no_mangle");
            never |= t.contains("inline(never)");
        } else if let Some(rest) = t.split("fn ").nth(1).filter(|_| pending) {
            let name: String = rest
                .chars()
                .take_while(|c| c.is_alphanumeric() || *c == '_')
                .collect();
            out.push((name.trim_start_matches("__").to_string(), never));
            (pending, never) = (false, false);
        } else {
            (pending, never) = (false, false);
        }
    }
    out
}

/// The `| "name" => some ⟨_, _, verified, correct⟩` arms of `specOf`: the theorems
/// (every component of the tuple that is not `_`), each qualified by `Builtins.`
/// (CuBound.lean opens `Builtins`). An arm has two: the harness `Verified` and the
/// build-independent `Correct`.
pub fn spec_of(text: &str) -> BTreeMap<String, Vec<String>> {
    text.lines()
        .filter_map(|l| {
            let rest = l.trim_start().strip_prefix("| \"")?;
            let (name, rest) = rest.split_once('"')?;
            let tuple = rest.split_once('⟨')?.1.split('⟩').next()?;
            let thms = tuple
                .split(',')
                .map(str::trim)
                .filter(|t| !t.is_empty() && *t != "_")
                .map(|t| format!("Builtins.{t}"))
                .collect();
            Some((name.to_string(), thms))
        })
        .collect()
}

/// The problems found, one line each, and the builtins with a theorem not listed in
/// `proved.txt` (pending specs), one line each.
pub fn problems(
    exported: &BTreeSet<String>,
    registry: &BTreeSet<String>,
    spec_of: &BTreeMap<String, Vec<String>>,
    proved: &BTreeSet<String>,
) -> (Vec<String>, Vec<String>) {
    let mut p = Vec::new();
    let mut pending = Vec::new();
    for n in exported.difference(registry) {
        p.push(format!(
            "{n}: exported by src/ but not a program-test builtin (program-test/src/registry.rs)"
        ));
    }
    for n in registry.difference(exported) {
        p.push(format!(
            "{n}: a program-test builtin that src/ does not export"
        ));
    }
    for n in registry {
        match spec_of.get(n) {
            None => p.push(format!("{n}: no specOf arm in {CU_BOUND}")),
            Some(ts) if ts.len() != 2 => p.push(format!(
                "{n}: the specOf arm in {CU_BOUND} must name two theorems \
                 (⟨_, _, {n}_verified, {n}_correct⟩), found {}",
                ts.len()
            )),
            Some(ts) => {
                for t in ts.iter().filter(|t| !proved.contains(*t)) {
                    pending.push(format!("{n}: {t} is not listed in {}", proved::FILE))
                }
            }
        }
    }
    (p, pending)
}

fn rust_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) -> Result<(), String> {
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = e.map_err(|e| e.to_string())?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|x| x == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

/// Whether the check passed (`Err`: the check could not run).
pub fn check_main(root: &Path) -> Result<bool, String> {
    let mut files = Vec::new();
    rust_files(&root.join("src"), &mut files)?;
    let mut exported = BTreeSet::new();
    let mut inlinable = Vec::new();
    for f in &files {
        for (name, never) in exports(&read(f)?) {
            if !never {
                inlinable.push(format!(
                    "{name}: exported by {} without #[inline(never)] (LTO could inline an \
                     unproved copy into its callers)",
                    f.strip_prefix(root).unwrap_or(f).display()
                ));
            }
            exported.insert(name);
        }
    }
    let registry: BTreeSet<String> = program_test::registry::BUILTINS
        .iter()
        .map(|b| b.name.to_string())
        .collect();
    let spec = spec_of(&read(&root.join(CU_BOUND))?);
    let listed = proved::names(&read(&root.join(proved::FILE))?);
    let (mut p, pending) = problems(&exported, &registry, &spec, &listed);
    p.extend(inlinable);
    let todo = list(&read(&root.join(LIST))?);
    p.extend(list_problems(&todo, &exported));
    let strict = matches!(
        std::env::var("LEAN_REQUIRE_PROVED").as_deref(),
        Ok("true" | "1")
    );
    for l in &p {
        eprintln!("{l}");
    }
    for l in &pending {
        eprintln!(
            "{l} (pending spec{})",
            if strict {
                ", not allowed here: LEAN_REQUIRE_PROVED"
            } else {
                ""
            }
        );
    }
    if p.is_empty() && (pending.is_empty() || !strict) {
        println!(
            "{} libcalls: exported, registered, Verified and Correct at their entry, {} listed as proved; {} to do in {LIST}",
            registry.len(),
            registry.len()
                - pending
                    .iter()
                    .filter_map(|l| l.split(':').next())
                    .collect::<BTreeSet<_>>()
                    .len(),
            todo.iter().filter(|e| !e.1).count()
        );
        return Ok(true);
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(xs: &[&str]) -> BTreeSet<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn exports_follow_no_mangle() {
        let src = "#[inline(never)]\n#[unsafe(no_mangle)]\npub extern \"C\" fn __multi3(a: u128) -> u128 {}\n\
                   fn helper() {}\n#[cfg_attr(target_arch = \"bpf\", unsafe(no_mangle))]\n\
                   pub unsafe extern \"C\" fn memcpy(d: *mut u8) {}\n";
        assert_eq!(
            exports(src),
            [("multi3".to_string(), true), ("memcpy".to_string(), false)]
        );
    }

    #[test]
    fn inline_never_is_per_function() {
        // The attribute must be on the export itself: one on an earlier function, or
        // separated from the export by other code, does not count.
        let src = "#[inline(never)]\nfn helper() {}\n#[unsafe(no_mangle)]\nfn __a() {}\n\
                   #[inline(never)]\nconst X: u8 = 0;\n#[unsafe(no_mangle)]\nfn __b() {}\n\
                   #[cfg(target_arch = \"bpf\")]\n/// doc\n#[inline(never)]\n\
                   #[cfg_attr(feature = \"weak-linkage\", linkage = \"weak_odr\")]\n\
                   #[cfg_attr(target_arch = \"bpf\", unsafe(no_mangle))]\nfn __c() {}\n\
                   #[inline(always)]\n#[unsafe(no_mangle)]\nfn d() {}\n";
        let e = exports(src);
        let names: Vec<_> = e.iter().map(|x| (x.0.as_str(), x.1)).collect();
        assert_eq!(
            names,
            [("a", false), ("b", false), ("c", true), ("d", false)]
        );
    }

    #[test]
    fn spec_of_arms() {
        let t = "  | \"multi3\" => some ⟨_, _, multi3_verified, multi3_correct⟩\n  \
                 | \"memcpy\" => some ⟨_, _, Mem.memcpy_verified, Mem.memcpy_correct⟩\n  | _ => none\n";
        let m = spec_of(t);
        assert_eq!(
            m["multi3"],
            ["Builtins.multi3_verified", "Builtins.multi3_correct"]
        );
        assert_eq!(
            m["memcpy"],
            [
                "Builtins.Mem.memcpy_verified",
                "Builtins.Mem.memcpy_correct"
            ]
        );
        assert_eq!(m.len(), 2);
    }

    #[test]
    fn every_link_is_required() {
        let thms = |ts: &[&str]| ts.iter().map(|t| t.to_string()).collect::<Vec<_>>();
        let spec: BTreeMap<_, _> = [(
            "a".to_string(),
            thms(&["Builtins.a_verified", "Builtins.a_correct"]),
        )]
        .into();
        let proved = set(&["Builtins.a_verified", "Builtins.a_correct"]);
        let count =
            |e: &[&str], r: &[&str], s: &BTreeMap<String, Vec<String>>, pr: &BTreeSet<String>| {
                let (p, pending) = problems(&set(e), &set(r), s, pr);
                (p.len(), pending.len())
            };
        assert_eq!(count(&["a"], &["a"], &spec, &proved), (0, 0));
        // exported but not registered, registered but not exported
        assert_eq!(count(&["a", "b"], &["a"], &spec, &proved), (1, 0));
        assert_eq!(count(&[], &["a"], &spec, &proved), (1, 0));
        // no spec; a spec not listed as proved is pending
        assert_eq!(count(&["a"], &["a"], &BTreeMap::new(), &proved), (1, 0));
        assert_eq!(count(&["a"], &["a"], &spec, &set(&[])), (0, 2));
        // the Correct theorem is required as well as the Verified one
        assert_eq!(
            count(&["a"], &["a"], &spec, &set(&["Builtins.a_verified"])),
            (0, 1)
        );
        // an arm without the Correct theorem
        let old: BTreeMap<_, _> = [("a".to_string(), thms(&["Builtins.a_verified"]))].into();
        assert_eq!(count(&["a"], &["a"], &old, &proved), (1, 0));
    }

    #[test]
    fn list_matches_exports() {
        let l = list("# h\n- [x] `__multi3`: mul\n- [ ] `__divti3`\n- [x] `memcpy`\ntext `x`\n");
        assert_eq!(
            l,
            [
                ("multi3".into(), true),
                ("divti3".into(), false),
                ("memcpy".into(), true)
            ]
        );
        assert!(list_problems(&l, &set(&["multi3", "memcpy"])).is_empty());
        assert_eq!(list_problems(&l, &set(&["multi3"])).len(), 1);
        assert_eq!(
            list_problems(&l, &set(&["multi3", "memcpy", "divti3"])).len(),
            1
        );
        let marked = "- [x] `bcmp` (not emitted): no\n- [x] `__negdf2` (not emitted)\n\
                      - [ ] `cbrt` (resolves upstream; not emitted elsewhere)\n";
        assert_eq!(
            list(marked),
            [
                ("bcmp".into(), true),
                ("negdf2".into(), true),
                ("cbrt".into(), false)
            ]
        );
        assert_eq!(not_emitted(marked), set(&["bcmp", "negdf2"]));
        let dup = list("- [x] `memcpy`\n- [ ] `memcpy`\n");
        assert_eq!(list_problems(&dup, &set(&["memcpy"])).len(), 1);
    }
}
