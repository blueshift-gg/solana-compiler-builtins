//! The Lean sources of the proofs, as `xtask prove-so` reads and re-uses them.
//!
//! Every builtin is proved for any program that holds its code
//! (CONTRIBUTING.md, "Proofs about a builtin's own code"): its
//! `<name>_correct_at` theorem (in `<Name>/General.lean`) takes a program `p`,
//! a slot `e`, `Contains p e Generated.Code.<name>`, and for a caller the
//! `CallsTo` facts of its call sites and `Contains` for each callee. This
//! module finds that theorem and its binders ([`find_correct_at`]), writes the
//! arguments for a program and slot ([`Binder`], `prove_so`), and re-creates a
//! builtin's proof modules with another code substituted for
//! `Generated.Code.<name>` ([`copy_tree`]).

use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

/// A module of `lean/Builtins`: its source and the modules it imports.
pub struct Module {
    pub imports: Vec<String>,
    pub src: String,
}

/// Every module of `lean/Builtins`, by module name.
pub struct Index {
    pub mods: BTreeMap<String, Module>,
}

/// The `import` lines at the head of a module (before its first command).
pub fn imports(src: &str) -> Vec<String> {
    let mut out = Vec::new();
    for l in src.lines() {
        let t = l.trim();
        if let Some(m) = t.strip_prefix("import ") {
            out.extend(m.split_whitespace().map(String::from));
        } else if !(t.is_empty() || t.starts_with("--")) {
            break;
        }
    }
    out
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let rd = std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    for f in rd {
        let p = f.map_err(|e| format!("{}: {e}", dir.display()))?.path();
        if p.is_dir() {
            walk(&p, out)?;
        } else if p.extension().is_some_and(|x| x == "lean") {
            out.push(p);
        }
    }
    Ok(())
}

impl Index {
    /// Read every module of `lean_dir/Builtins` (module names from paths).
    pub fn read(lean_dir: &Path) -> Result<Index, String> {
        let mut files = Vec::new();
        walk(&lean_dir.join("Builtins"), &mut files)?;
        let mut mods = BTreeMap::new();
        for p in files {
            let rel = p.strip_prefix(lean_dir).unwrap().with_extension("");
            let name = rel
                .components()
                .map(|c| c.as_os_str().to_string_lossy().into_owned())
                .collect::<Vec<_>>()
                .join(".");
            let src = std::fs::read_to_string(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            mods.insert(
                name,
                Module {
                    imports: imports(&src),
                    src,
                },
            );
        }
        Ok(Index { mods })
    }

    /// The modules that import one of `roots`, transitively, and `roots`.
    pub fn affected(&self, roots: &BTreeSet<String>) -> BTreeSet<String> {
        let mut out: BTreeSet<String> = roots.clone();
        loop {
            let more: Vec<String> = self
                .mods
                .iter()
                .filter(|(n, m)| !out.contains(*n) && m.imports.iter().any(|i| out.contains(i)))
                .map(|(n, _)| n.clone())
                .collect();
            if more.is_empty() {
                return out;
            }
            out.extend(more);
        }
    }

    /// The full name of the declaration `name` (a theorem, def or abbrev),
    /// written as `name` in namespace `ns`: the one in the innermost enclosing
    /// namespace, as Lean resolves it.
    pub fn resolve(&self, name: &str, ns: &str) -> Option<String> {
        let mut best: Option<String> = None;
        for m in self.mods.values() {
            for d in decls(&m.src) {
                if d.ends_with(&format!(".{name}")) || d == name {
                    let dns = d.strip_suffix(name).unwrap_or("").trim_end_matches('.');
                    let encloses =
                        dns.is_empty() || ns == dns || ns.starts_with(&format!("{dns}."));
                    if encloses && best.as_ref().is_none_or(|b| b.len() < d.len()) {
                        best = Some(d);
                    }
                }
            }
        }
        best
    }
}

/// The namespace open at each line of `src` (`namespace`, `section` and
/// `end`), as the full prefix (`Builtins.Float`).
fn namespaces(src: &str) -> Vec<String> {
    let mut stack: Vec<Option<String>> = Vec::new();
    let mut out = Vec::new();
    for l in src.lines() {
        let t = l.trim_end();
        if let Some(n) = t.strip_prefix("namespace ") {
            stack.push(Some(n.trim().to_string()));
        } else if t == "section" || t.starts_with("section ") || t == "noncomputable section" {
            stack.push(None);
        } else if (t == "end" || t.starts_with("end ")) && !l.starts_with(' ') {
            stack.pop();
        }
        out.push(
            stack
                .iter()
                .flatten()
                .cloned()
                .collect::<Vec<_>>()
                .join("."),
        );
    }
    out
}

/// The full names of the top-level `theorem`/`def`/`abbrev` declarations of
/// a module (a declaration line starts at column 0, after modifiers).
pub fn decls(src: &str) -> Vec<String> {
    let ns = namespaces(src);
    let mut out = Vec::new();
    for (k, l) in src.lines().enumerate() {
        let mut t = l;
        for m in [
            "private ",
            "protected ",
            "noncomputable ",
            "@[simp] ",
            "@[reducible] ",
        ] {
            t = t.strip_prefix(m).unwrap_or(t);
        }
        for kw in ["theorem ", "def ", "abbrev ", "lemma "] {
            if let Some(r) = t.strip_prefix(kw) {
                let n: String = r
                    .chars()
                    .take_while(|c| !c.is_whitespace() && *c != ':' && *c != '(')
                    .collect();
                if !n.is_empty() {
                    let p = &ns[k];
                    out.push(if p.is_empty() { n } else { format!("{p}.{n}") });
                }
            }
        }
    }
    out
}

/// One binder group `(names : ty)` of a theorem's signature.
#[derive(Debug, Clone, PartialEq)]
pub struct Binder {
    pub names: Vec<String>,
    pub ty: String,
}

/// A builtin's `<name>_correct_at` theorem.
#[derive(Debug, Clone, PartialEq)]
pub struct CorrectAt {
    /// The module that proves it (`Builtins.Float.Fmod.General`).
    pub module: String,
    /// Its full name (`Builtins.Float.fmod_correct_at`).
    pub theorem: String,
    /// The namespace it is stated in.
    pub ns: String,
    /// The full name of the semantics it concludes (`Builtins.Float.fmodSem`).
    pub sem: String,
    pub binders: Vec<Binder>,
}

/// The binder groups and the conclusion of a signature (the text between a
/// theorem's name and its `:=`).
pub fn parse_signature(sig: &str) -> Result<(Vec<Binder>, String), String> {
    let s: Vec<char> = sig.chars().collect();
    let mut i = 0;
    let mut binders = Vec::new();
    loop {
        while i < s.len() && s[i].is_whitespace() {
            i += 1;
        }
        if i >= s.len() {
            return Err("no conclusion".into());
        }
        if s[i] == ':' {
            let concl: String = s[i + 1..].iter().collect();
            return Ok((
                binders,
                concl.split_whitespace().collect::<Vec<_>>().join(" "),
            ));
        }
        let close = match s[i] {
            '(' => ')',
            '{' => '}',
            '[' => ']',
            c => return Err(format!("unexpected {c:?} in a signature")),
        };
        let open = s[i];
        let mut depth = 0;
        let start = i;
        loop {
            if i >= s.len() {
                return Err("unbalanced binder".into());
            }
            if s[i] == open {
                depth += 1;
            } else if s[i] == close {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            i += 1;
        }
        let inner: String = s[start + 1..i].iter().collect();
        i += 1;
        let (names, ty) = inner
            .split_once(" : ")
            .ok_or_else(|| format!("binder without a type: {inner}"))?;
        binders.push(Binder {
            names: names.split_whitespace().map(String::from).collect(),
            ty: ty.split_whitespace().collect::<Vec<_>>().join(" "),
        });
    }
}

/// Find `<name>_correct_at` among the modules of `idx`.
pub fn find_correct_at(idx: &Index, name: &str) -> Result<CorrectAt, String> {
    let thm = format!("{name}_correct_at");
    for (mname, m) in &idx.mods {
        let ns = namespaces(&m.src);
        let lines: Vec<&str> = m.src.lines().collect();
        let Some(k) = lines.iter().position(|l| {
            l.strip_prefix("theorem ")
                .and_then(|r| r.strip_prefix(&thm))
                .is_some_and(|r| r.is_empty() || r.starts_with([' ', '\n']))
        }) else {
            continue;
        };
        let mut sig = lines[k]["theorem ".len() + thm.len()..].to_string();
        let mut j = k;
        while !sig.trim_end().ends_with(":=") {
            j += 1;
            let l = lines.get(j).ok_or(format!("{mname}: {thm} has no `:=`"))?;
            sig.push(' ');
            sig.push_str(l);
        }
        let sig = sig.trim_end().strip_suffix(":=").unwrap();
        let (binders, concl) = parse_signature(sig).map_err(|e| format!("{mname}: {thm}: {e}"))?;
        let sem = concl
            .strip_prefix("Correct p e ")
            .ok_or_else(|| format!("{mname}: {thm} does not conclude `Correct p e _`: {concl}"))?;
        let ns = ns[k].clone();
        let sem = idx
            .resolve(sem, &ns)
            .ok_or_else(|| format!("{mname}: cannot find {sem}"))?;
        return Ok(CorrectAt {
            module: mname.clone(),
            theorem: format!("{ns}.{thm}"),
            ns,
            sem,
            binders,
        });
    }
    Err(format!("no module proves {thm}"))
}

/// The elements of the list `def <name> : List Nat := [...]` (`full` is its
/// full name; the list is looked up by its last component).
pub fn list_items(idx: &Index, full: &str) -> Option<Vec<u64>> {
    let short = full.rsplit('.').next()?;
    for m in idx.mods.values() {
        for l in m.src.lines() {
            if let Some(r) = l.strip_prefix(&format!("def {short} : List Nat := [")) {
                let items = r.split(']').next()?;
                return items
                    .split(',')
                    .filter(|x| !x.trim().is_empty())
                    .map(|x| x.trim().parse().ok())
                    .collect();
            }
        }
    }
    None
}

/// A declaration's source range, as `ProveSoDeps.lean` prints it.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Range {
    pub line: usize,
    pub col: usize,
    pub end_line: usize,
    pub end_col: usize,
}

impl Range {
    fn overlaps(&self, o: &Range) -> bool {
        (self.line, self.col) < (o.end_line, o.end_col)
            && (o.line, o.col) < (self.end_line, self.end_col)
    }
}

/// What a theorem needs (`lean/ProveSoDeps.lean`): the modules `Builtins.*` of
/// its module's closure; the declarations it uses, by module; and those it
/// does not use that use a builtin's code (`Builtins.Generated.Code.*`), the
/// ones a re-run leaves out.
#[derive(Debug, Default)]
pub struct Deps {
    pub modules: BTreeSet<String>,
    pub used: BTreeMap<String, Vec<Range>>,
    pub unused: BTreeMap<String, Vec<Range>>,
}

pub fn parse_deps(out: &str) -> Result<Deps, String> {
    let mut d = Deps::default();
    for l in out.lines() {
        // The name is last and may hold spaces (`«term e₀»`).
        let w: Vec<&str> = l.splitn(9, ' ').collect();
        match w.as_slice() {
            ["M", m] => {
                d.modules.insert(m.to_string());
            }
            ["D", m, u, c, a, b, e, f, _] => {
                let n = |s: &str| s.parse::<usize>().map_err(|_| format!("bad line: {l}"));
                let r = Range {
                    line: n(a)?,
                    col: n(b)?,
                    end_line: n(e)?,
                    end_col: n(f)?,
                };
                if *u == "1" {
                    d.used.entry(m.to_string()).or_default().push(r);
                } else if *c == "1" {
                    d.unused.entry(m.to_string()).or_default().push(r);
                }
            }
            [""] => {}
            _ => return Err(format!("ProveSoDeps: unexpected line {l:?}")),
        }
    }
    Ok(d)
}

/// The byte offset of (1-based line, character column) in `src`.
fn offset(src: &str, line: usize, col: usize) -> usize {
    let mut at = 0;
    for (k, l) in src.split_inclusive('\n').enumerate() {
        if k + 1 == line {
            return at + l.char_indices().nth(col).map_or(l.len(), |(b, _)| b);
        }
        at += l.len();
    }
    src.len()
}

/// Whether `src[a..]` is a whole theorem that can be left out: after its doc
/// comment and attributes, a `theorem`/`lemma` (not a definition, nor a tactic
/// `elab`/`macro`, which no term mentions but a proof may run), alone on its
/// lines (not the body of an `open … in`).
fn removable(src: &str, a: usize) -> bool {
    let before = src[..a].trim_end_matches([' ', '\t']);
    if !(before.is_empty() || before.ends_with('\n')) || before.trim_end().ends_with(" in") {
        return false;
    }
    let mut t = &src[a..];
    loop {
        t = t.trim_start();
        if t.starts_with("/--") {
            match t.find("-/") {
                Some(k) => t = &t[k + 2..],
                None => return false,
            }
        } else if t.starts_with("@[") {
            match t.find(']') {
                Some(k) => t = &t[k + 1..],
                None => return false,
            }
        } else {
            break;
        }
    }
    for m in ["private ", "protected ", "noncomputable "] {
        t = t.strip_prefix(m).unwrap_or(t);
    }
    ["theorem ", "lemma "].iter().any(|k| t.starts_with(k))
}

/// `src` without the theorems at `drop` that overlap none at
/// `keep` ([`removable`]).
pub fn strip_decls(src: &str, keep: &[Range], drop: &[Range]) -> String {
    let mut cut: Vec<(usize, usize)> = drop
        .iter()
        .filter(|r| !keep.iter().any(|k| k.overlaps(r)))
        .map(|r| {
            (
                offset(src, r.line, r.col),
                offset(src, r.end_line, r.end_col),
            )
        })
        .filter(|&(a, _)| removable(src, a))
        .collect();
    cut.sort();
    let mut out = String::new();
    let mut at = 0;
    for (a, b) in cut {
        if a < at {
            at = at.max(b);
            continue;
        }
        out.push_str(&src[at..a]);
        at = b;
    }
    out.push_str(&src[at..]);
    out
}

/// `src` with its import lines replaced by `imports`.
pub fn replace_imports(src: &str, imports: &[String]) -> String {
    let mut out: String = imports.iter().map(|i| format!("import {i}\n")).collect();
    let mut head = true;
    for l in src.split_inclusive('\n') {
        let t = l.trim();
        if head && (t.starts_with("import ") || t.is_empty() || t.starts_with("--")) {
            continue;
        }
        head = false;
        out.push_str(l);
    }
    out
}

/// Re-create the modules of the theorem of `deps` under `prefix` (module
/// `Builtins.X` becomes `<prefix>.Builtins.X`, in `dir`), with each module of
/// `code` (module name -> its new source) in place of the original: every
/// module of its closure that imports one of them, transitively, is copied
/// with those imports renamed and without the theorems about the code that
/// the theorem does not use (the no-vacuity and witness theorems, which are
/// about the harness's code); the others are imported as they are. Returns
/// the new name of each copied module, by its original name.
pub fn copy_tree(
    idx: &Index,
    deps: &Deps,
    code: &BTreeMap<String, String>,
    prefix: &str,
    dir: &Path,
) -> Result<BTreeMap<String, String>, String> {
    let roots: BTreeSet<String> = code.keys().cloned().collect();
    let affected: BTreeSet<String> = idx
        .affected(&roots)
        .into_iter()
        .filter(|m| deps.modules.contains(m) || roots.contains(m))
        .collect();
    let rename = |m: &str| format!("{prefix}.{m}");
    let mut done = BTreeMap::new();
    for m in &affected {
        let new_src = if let Some(src) = code.get(m) {
            src.clone()
        } else {
            let imports: Vec<String> = idx.mods[m]
                .imports
                .iter()
                .map(|i| {
                    if affected.contains(i) {
                        rename(i)
                    } else {
                        i.clone()
                    }
                })
                .collect();
            let keep = deps.used.get(m).cloned().unwrap_or_default();
            let drop = deps.unused.get(m).cloned().unwrap_or_default();
            replace_imports(&strip_decls(&idx.mods[m].src, &keep, &drop), &imports)
        };
        let path = dir.join(format!("{}.lean", m.replace('.', "/")));
        std::fs::create_dir_all(path.parent().unwrap())
            .map_err(|e| format!("{}: {e}", path.display()))?;
        std::fs::write(&path, new_src).map_err(|e| format!("{}: {e}", path.display()))?;
        done.insert(m.clone(), rename(m));
    }
    Ok(done)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signature_binders() {
        let (b, c) = parse_signature(
            " (p : Program) (e e' : Nat) (h : Contains p e Generated.Code.subdf3)\n    (hc : CallsTo p (e + 3) e') :\n    Correct p e subdf3Sem ",
        )
        .unwrap();
        assert_eq!(c, "Correct p e subdf3Sem");
        assert_eq!(b.len(), 4);
        assert_eq!(b[1].names, ["e", "e'"]);
        assert_eq!(b[3].ty, "CallsTo p (e + 3) e'");
    }

    #[test]
    fn imports_and_namespaces() {
        let src = "import A\nimport B.C\n\n/-! doc\nimport D -/\nnamespace X.Y\nsection\ndef f := 1\nend\ntheorem g : True := trivial\nend X.Y\n";
        assert_eq!(imports(src), ["A", "B.C"]);
        assert_eq!(decls(src), ["X.Y.f", "X.Y.g"]);
        assert_eq!(
            replace_imports(src, &["Q".into()]),
            "import Q\n/-! doc\nimport D -/\nnamespace X.Y\nsection\ndef f := 1\nend\ntheorem g : True := trivial\nend X.Y\n"
        );
    }

    #[test]
    fn strip_keeps_used_and_nested() {
        let src = "a\n/-- d -/\ntheorem x : 1 = 1 := rfl\ntheorem yé : 2 = 2 := rfl\nz\n";
        let r = |line, col, end_line, end_col| Range {
            line,
            col,
            end_line,
            end_col,
        };
        // Drop lines 2-3 (`x` with its doc), keep `yé`.
        let out = strip_decls(src, &[r(4, 0, 4, 25)], &[r(2, 0, 3, 24)]);
        assert_eq!(out, "a\n\ntheorem yé : 2 = 2 := rfl\nz\n");
        // An unused range around a used one stays.
        let out = strip_decls(src, &[r(3, 0, 3, 24)], &[r(2, 0, 4, 25)]);
        assert_eq!(out, src);
        // Only whole theorems: not mid-line, not a definition, not a tactic.
        let out = strip_decls(src, &[], &[r(4, 10, 4, 11)]);
        assert_eq!(out, src);
        let tac = "open A in\ntheorem u : True := trivial\ndef w := 1\n/-- t -/\nscoped macro \"t\" : tactic => `(tactic| rfl)\nv\n";
        let drop = [r(2, 0, 2, 27), r(3, 0, 3, 10), r(4, 0, 5, 38)];
        assert_eq!(strip_decls(tac, &[], &drop), tac);
        // Columns are characters: a theorem after a line with an `é`.
        let src = "-- é\n@[simp] theorem é : 2 = 2 := rfl\nz\n";
        assert_eq!(strip_decls(src, &[], &[r(2, 0, 2, 32)]), "-- é\n\nz\n");
    }

    #[test]
    fn deps_lines() {
        let d = parse_deps(
            "M A\nM B\nD A 1 1 3 0 4 5 A.x\nD B 0 1 1 0 2 0 B.y\nD B 0 0 3 0 4 0 B.«term e₀»\n",
        )
        .unwrap();
        assert_eq!(d.modules.len(), 2);
        assert_eq!(d.used["A"].len(), 1);
        // Unused and about the code: left out; unused otherwise: kept.
        assert_eq!(d.unused["B"].len(), 1);
        assert_eq!(d.unused["B"][0].end_line, 2);
        assert!(parse_deps("X\n").is_err());
    }
}
