//! `cu-check` and `cu-diff`: the CU baselines (`program-test/cu/<name>.txt`,
//! format in `program_test::host::baseline`) of the working tree against the
//! same files at another revision.

use std::{collections::BTreeMap, fmt::Write as _, fs, path::Path};

use program_test::host::baseline;

use crate::git;

/// The baseline directory, relative to the repository root.
pub const DIR: &str = "program-test/cu";

/// Baseline file texts by path (relative to the repository root).
pub type Files = BTreeMap<String, String>;

fn parse(path: &str, text: &str) -> Result<Vec<(String, u64)>, String> {
    baseline::parse(text).map_err(|e| format!("{path}: {e}"))
}

/// Compares the baselines at the base (`base`) with the working tree
/// (`head`): returns the report and whether it passes. It fails if a
/// scenario's CU rose, if a scenario of a base file is missing in the tree
/// (renamed or removed), or if a base file is missing (all its scenarios are
/// listed); otherwise renaming or deleting a scenario would hide an increase.
/// New scenarios and new files do not count.
pub fn check(base: &Files, head: &Files) -> Result<(String, bool), String> {
    let mut out = String::new();
    let mut ok = true;
    for (path, text) in base {
        let old = parse(path, text)?;
        let Some(head_text) = head.get(path) else {
            let _ = writeln!(out, "{path}: baseline file removed; its scenarios were:");
            for (n, cu) in &old {
                let _ = writeln!(out, "  {n} {cu}");
            }
            ok = false;
            continue;
        };
        let new = parse(path, head_text)?;
        let old_cu: BTreeMap<&str, u64> = old.iter().map(|(n, cu)| (n.as_str(), *cu)).collect();
        let new_cu: BTreeMap<&str, u64> = new.iter().map(|(n, cu)| (n.as_str(), *cu)).collect();
        let mut lines = Vec::new();
        for (n, cu) in &new_cu {
            match old_cu.get(n) {
                Some(&o) if *cu > o => {
                    lines.push(format!("{path}: {n} {o} -> {cu} (+{})", cu - o));
                }
                _ => {}
            }
        }
        for (n, o) in &old_cu {
            if !new_cu.contains_key(n) {
                lines.push(format!("{path}: {n} {o} -> missing (renamed or removed)"));
            }
        }
        lines.sort();
        for l in &lines {
            let _ = writeln!(out, "{l}");
        }
        ok &= lines.is_empty();
    }
    Ok((out, ok))
}

/// One scenario on either side (`None`: absent on that side).
#[derive(Debug, PartialEq)]
pub struct Row {
    pub name: String,
    pub base: Option<u64>,
    pub head: Option<u64>,
}

/// One baseline file at the base and in the tree, by scenario name.
#[derive(Debug)]
pub struct FileDiff {
    pub name: String,
    pub rows: Vec<Row>,
}

impl FileDiff {
    /// `base` / `head`: the file's text on each side, `None` if absent.
    pub fn new(name: &str, base: Option<&str>, head: Option<&str>) -> Result<Self, String> {
        let path = format!("{DIR}/{name}.txt");
        let mut sides: BTreeMap<String, (Option<u64>, Option<u64>)> = BTreeMap::new();
        for (n, cu) in parse(&path, base.unwrap_or(""))? {
            sides.entry(n).or_default().0 = Some(cu);
        }
        for (n, cu) in parse(&path, head.unwrap_or(""))? {
            sides.entry(n).or_default().1 = Some(cu);
        }
        let rows = sides
            .into_iter()
            .map(|(name, (base, head))| Row { name, base, head })
            .collect();
        Ok(Self {
            name: name.to_string(),
            rows,
        })
    }

    /// `(base, head)` over every scenario, an absent side counting as 0.
    pub fn sum(&self) -> (u64, u64) {
        self.rows.iter().fold((0, 0), |(b, h), r| {
            (b + r.base.unwrap_or(0), h + r.head.unwrap_or(0))
        })
    }

    /// `(base, head)` over the scenarios present on both sides.
    pub fn sum_common(&self) -> (u64, u64) {
        self.rows
            .iter()
            .filter_map(|r| Some((r.base?, r.head?)))
            .fold((0, 0), |(b, h), (rb, rh)| (b + rb, h + rh))
    }

    /// The rows that are new, removed or whose CU changed.
    pub fn changed(&self) -> impl Iterator<Item = &Row> {
        self.rows.iter().filter(|r| r.base != r.head)
    }
}

fn delta((b, h): (u64, u64)) -> i64 {
    h as i64 - b as i64
}

/// Per file: `== name`, then `name  base  head  delta` per scenario (`new` /
/// `removed` for a side that is absent), `sum` and `sum (common)`.
pub fn render_text(diffs: &[FileDiff]) -> String {
    let mut out = String::new();
    for d in diffs {
        let _ = writeln!(out, "== {}", d.name);
        for r in &d.rows {
            let _ = match (r.base, r.head) {
                (Some(b), Some(h)) => {
                    writeln!(out, "{:<28} {b:>8} {h:>8} {:>+8}", r.name, delta((b, h)))
                }
                (None, Some(h)) => writeln!(out, "{:<28} {:>8} {h:>8} {:>8}", r.name, "new", "new"),
                (Some(b), None) => {
                    writeln!(
                        out,
                        "{:<28} {b:>8} {:>8} {:>8}",
                        r.name, "removed", "removed"
                    )
                }
                (None, None) => unreachable!(),
            };
        }
        for (label, s) in [("sum", d.sum()), ("sum (common)", d.sum_common())] {
            let _ = writeln!(out, "{label:<28} {:>8} {:>8} {:>+8}", s.0, s.1, delta(s));
        }
    }
    out
}

/// A Markdown summary: per file with a change, a table of the changed, new and
/// removed scenarios plus the file's sums; "No changes." if there are none.
pub fn render_markdown(base: &str, diffs: &[FileDiff]) -> String {
    let mut out = format!("### CU diff against `{base}`\n\n");
    let mut any = false;
    for d in diffs {
        let changed: Vec<&Row> = d.changed().collect();
        if changed.is_empty() {
            continue;
        }
        any = true;
        let _ = writeln!(
            out,
            "**{}** ({} of {} scenarios changed)\n",
            d.name,
            changed.len(),
            d.rows.len()
        );
        let _ = writeln!(out, "| scenario | base | head | delta |");
        let _ = writeln!(out, "| --- | ---: | ---: | ---: |");
        for r in changed {
            let cell =
                |v: Option<u64>, absent: &str| v.map_or(absent.to_string(), |v| v.to_string());
            let d = match (r.base, r.head) {
                (Some(b), Some(h)) => format!("{:+}", delta((b, h))),
                (None, _) => "new".to_string(),
                (_, None) => "removed".to_string(),
            };
            let _ = writeln!(
                out,
                "| `{}` | {} | {} | {d} |",
                r.name,
                cell(r.base, "—"),
                cell(r.head, "—")
            );
        }
        for (label, s) in [("sum", d.sum()), ("sum (common)", d.sum_common())] {
            let _ = writeln!(out, "| *{label}* | {} | {} | {:+} |", s.0, s.1, delta(s));
        }
        out.push('\n');
    }
    if !any {
        out.push_str("No changes.\n");
    }
    out
}

fn tree_file(root: &Path, path: &str) -> Result<Option<String>, String> {
    let p = root.join(path);
    if !p.is_file() {
        return Ok(None);
    }
    fs::read_to_string(&p)
        .map(Some)
        .map_err(|e| format!("{}: {e}", p.display()))
}

/// Exit status 2 on a bad base, else whether the check passed.
pub fn check_main(root: &Path, base: &str) -> Result<bool, String> {
    let mut base_files = Files::new();
    let mut head_files = Files::new();
    for path in git::ls_tree(root, base, DIR)? {
        let text = git::show(root, base, &path)?
            .ok_or_else(|| format!("{path} listed at {base} but unreadable"))?;
        if let Some(t) = tree_file(root, &path)? {
            head_files.insert(path.clone(), t);
        }
        base_files.insert(path, text);
    }
    let (report, ok) = check(&base_files, &head_files)?;
    print!("{report}");
    if ok {
        println!("no CU increases or missing baselines against {base}");
    } else {
        eprintln!(
            "CU increased, or baselines disappeared, against {base} (add the cu-regression-ok label if intended)"
        );
    }
    Ok(ok)
}

/// The per-file diffs for `names` (default: every baseline file at the base or
/// in the tree).
pub fn diff_main(root: &Path, base: &str, names: &[String]) -> Result<Vec<FileDiff>, String> {
    let names: Vec<String> = if names.is_empty() {
        let mut all: Vec<String> = git::ls_tree(root, base, DIR)?;
        for e in fs::read_dir(root.join(DIR)).map_err(|e| format!("{DIR}: {e}"))? {
            let e = e.map_err(|e| format!("{DIR}: {e}"))?;
            all.push(format!("{DIR}/{}", e.file_name().to_string_lossy()));
        }
        let mut all: Vec<String> = all
            .iter()
            .filter_map(|p| p.strip_prefix(&format!("{DIR}/"))?.strip_suffix(".txt"))
            .map(str::to_string)
            .collect();
        all.sort();
        all.dedup();
        all
    } else {
        names.to_vec()
    };
    names
        .iter()
        .map(|name| {
            let path = format!("{DIR}/{name}.txt");
            let (b, h) = (git::show(root, base, &path)?, tree_file(root, &path)?);
            if b.is_none() && h.is_none() {
                return Err(format!(
                    "no baseline file for {name} at {base} or in the tree"
                ));
            }
            FileDiff::new(name, b.as_deref(), h.as_deref())
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn files(list: &[(&str, &str)]) -> Files {
        list.iter()
            .map(|(p, t)| (format!("{DIR}/{p}.txt"), t.to_string()))
            .collect()
    }

    const BASE: &str = "a 10\nb 20\n";

    #[test]
    fn unchanged_passes() {
        let (out, ok) = check(&files(&[("x", BASE)]), &files(&[("x", BASE)])).unwrap();
        assert!(ok);
        assert_eq!(out, "");
    }

    #[test]
    fn increase_fails() {
        let (out, ok) = check(&files(&[("x", BASE)]), &files(&[("x", "a 10\nb 21\n")])).unwrap();
        assert!(!ok);
        assert_eq!(out, "program-test/cu/x.txt: b 20 -> 21 (+1)\n");
    }

    #[test]
    fn decrease_passes() {
        let (out, ok) = check(&files(&[("x", BASE)]), &files(&[("x", "a 9\nb 1\n")])).unwrap();
        assert!(ok);
        assert_eq!(out, "");
    }

    #[test]
    fn renamed_scenario_fails() {
        // The rename hides an increase of `b`.
        let (out, ok) = check(&files(&[("x", BASE)]), &files(&[("x", "a 10\nb2 99\n")])).unwrap();
        assert!(!ok);
        assert_eq!(
            out,
            "program-test/cu/x.txt: b 20 -> missing (renamed or removed)\n"
        );
    }

    #[test]
    fn deleted_file_fails() {
        let base = files(&[("x", BASE), ("y", "c 5\n")]);
        let (out, ok) = check(&base, &files(&[("y", "c 5\n")])).unwrap();
        assert!(!ok);
        assert_eq!(
            out,
            "program-test/cu/x.txt: baseline file removed; its scenarios were:\n  a 10\n  b 20\n"
        );
    }

    #[test]
    fn new_scenario_and_new_file_pass() {
        let head = files(&[("x", "a 10\nb 20\nc 999\n"), ("y", "d 1000\n")]);
        let (out, ok) = check(&files(&[("x", BASE)]), &head).unwrap();
        assert!(ok);
        assert_eq!(out, "");
    }

    #[test]
    fn failures_sorted_within_a_file() {
        let (out, ok) = check(
            &files(&[("x", "a 1\nb 1\nc 1\n")]),
            &files(&[("x", "c 2\na 2\n")]),
        )
        .unwrap();
        assert!(!ok);
        assert_eq!(
            out,
            "program-test/cu/x.txt: a 1 -> 2 (+1)\n\
             program-test/cu/x.txt: b 1 -> missing (renamed or removed)\n\
             program-test/cu/x.txt: c 1 -> 2 (+1)\n"
        );
    }

    #[test]
    fn malformed_baseline_is_an_error() {
        assert!(check(&files(&[("x", "a ten\n")]), &files(&[("x", BASE)])).is_err());
        assert!(check(&files(&[("x", BASE)]), &files(&[("x", "a\n")])).is_err());
    }

    fn sample() -> FileDiff {
        FileDiff::new(
            "x",
            Some("a 10\nb 20\ngone 5\n"),
            Some("a 10\nb 15\nnew 7\n"),
        )
        .unwrap()
    }

    #[test]
    fn diff_sums() {
        let d = sample();
        // sum: a missing side counts as 0; sum (common): a and b only.
        assert_eq!(d.sum(), (35, 32));
        assert_eq!(d.sum_common(), (30, 25));
        let names: Vec<&str> = d.changed().map(|r| r.name.as_str()).collect();
        assert_eq!(names, ["b", "gone", "new"]);
    }

    #[test]
    fn diff_text() {
        assert_eq!(
            render_text(&[sample()]),
            "== x\n\
             a                                  10       10       +0\n\
             b                                  20       15       -5\n\
             gone                                5  removed  removed\n\
             new                               new        7      new\n\
             sum                                35       32       -3\n\
             sum (common)                       30       25       -5\n"
        );
    }

    #[test]
    fn diff_absent_file() {
        let d = FileDiff::new("x", None, Some("a 3\n")).unwrap();
        assert_eq!((d.sum(), d.sum_common()), ((0, 3), (0, 0)));
        let d = FileDiff::new("x", Some("a 3\n"), None).unwrap();
        assert_eq!((d.sum(), d.sum_common()), ((3, 0), (0, 0)));
    }

    #[test]
    fn diff_markdown() {
        let same = FileDiff::new("same", Some(BASE), Some(BASE)).unwrap();
        assert_eq!(
            render_markdown("origin/master", &[same]),
            "### CU diff against `origin/master`\n\nNo changes.\n"
        );
        let same = FileDiff::new("same", Some(BASE), Some(BASE)).unwrap();
        let md = render_markdown("origin/master", &[same, sample()]);
        assert_eq!(
            md,
            "### CU diff against `origin/master`\n\n\
             **x** (3 of 4 scenarios changed)\n\n\
             | scenario | base | head | delta |\n\
             | --- | ---: | ---: | ---: |\n\
             | `b` | 20 | 15 | -5 |\n\
             | `gone` | 5 | — | removed |\n\
             | `new` | — | 7 | new |\n\
             | *sum* | 35 | 32 | -3 |\n\
             | *sum (common)* | 30 | 25 | -5 |\n\n"
        );
    }
}
