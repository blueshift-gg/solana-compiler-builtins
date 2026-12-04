//! Developer tasks, run as `cargo xtask <task>` from the repository root.
//! `cu-check` and `cu-diff`: see `cu.rs`.

mod cu;
mod git;

use std::path::Path;

const USAGE: &str = "usage: xtask cu-check <base-ref>
       xtask cu-diff [--markdown] <base-ref> [name...]

cu-check: fail if a CU baseline (program-test/cu/*.txt) of the working tree is worse
  than at <base-ref>: a scenario's CU rose, a scenario is missing (renamed or removed),
  or a baseline file is missing. New scenarios and new files do not count.

cu-diff: per scenario of program-test/cu/<name>.txt (default: every file on either
  side), `name base head delta` against <base-ref> (`new` / `removed` where a side
  is absent), the per-file sum (an absent side counts as 0) and `sum (common)`,
  the sum over the scenarios present on both sides
  --markdown      only the new, removed and changed scenarios and each such file's
                  sums, as Markdown tables (\"No changes.\" if none)";

fn usage_exit(msg: &str) -> ! {
    eprintln!("{msg}\n{USAGE}");
    std::process::exit(2)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .to_path_buf();
    match args.first().map(String::as_str) {
        Some("cu-check") => cu_check_main(&root, &args[1..]),
        Some("cu-diff") => cu_diff_main(&root, &args[1..]),
        _ => usage_exit("missing subcommand"),
    }
}

/// Exits with status 2 unless `base` names a commit.
fn require_commit(root: &Path, base: &str) {
    match git::is_commit(root, base) {
        Ok(true) => {}
        Ok(false) => {
            eprintln!("unknown base ref: {base}");
            std::process::exit(2)
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2)
        }
    }
}

fn cu_check_main(root: &Path, args: &[String]) {
    let [base] = args else {
        usage_exit("cu-check takes one argument, the base ref")
    };
    require_commit(root, base);
    match cu::check_main(root, base) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("cu-check: {e}");
            std::process::exit(2)
        }
    }
}

fn cu_diff_main(root: &Path, args: &[String]) {
    let markdown = args.iter().any(|a| a == "--markdown");
    let mut rest = args.iter().filter(|a| *a != "--markdown").cloned();
    let Some(base) = rest.next() else {
        usage_exit("cu-diff needs a base ref")
    };
    let names: Vec<String> = rest.collect();
    if let Some(a) = names.iter().find(|a| a.starts_with('-')) {
        usage_exit(&format!("unknown argument {a}"));
    }
    require_commit(root, &base);
    match cu::diff_main(root, &base, &names) {
        Ok(diffs) if markdown => print!("{}", cu::render_markdown(&base, &diffs)),
        Ok(diffs) => print!("{}", cu::render_text(&diffs)),
        Err(e) => {
            eprintln!("cu-diff: {e}");
            std::process::exit(2)
        }
    }
}
