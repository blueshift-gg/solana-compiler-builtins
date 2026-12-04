//! `proved-check`: no theorem listed in `lean/proved.txt` at another revision
//! may be missing from the working tree's list. `scripts/lean-check.sh` only
//! enforces the rules for the theorems that are listed, so deleting a line
//! would let its proof regress to `sorry` with CI green. Theorems are compared
//! by name (the second field), so moving one to another module is fine; new
//! entries do not count.

use std::{collections::BTreeSet, path::Path};

use crate::git;

/// The list, relative to the repository root.
pub const FILE: &str = "lean/proved.txt";

/// The theorem names (second field) of `module theorem` lines; `#` comments
/// and lines with fewer than two fields are ignored.
pub fn names(text: &str) -> BTreeSet<String> {
    text.lines()
        .filter_map(|l| l.split('#').next()?.split_whitespace().nth(1))
        .map(str::to_string)
        .collect()
}

/// The theorems listed in `base` but not in `head`, sorted.
pub fn removed(base: &str, head: &str) -> Vec<String> {
    names(base).difference(&names(head)).cloned().collect()
}

/// Whether the check passed (`Err`: the check could not run).
pub fn check_main(root: &Path, base: &str) -> Result<bool, String> {
    let Some(base_text) = git::show(root, base, FILE)? else {
        println!("no {FILE} at {base}; nothing to compare");
        return Ok(true);
    };
    let path = root.join(FILE);
    if !path.is_file() {
        eprintln!("{FILE} is missing");
        return Ok(false);
    }
    let head_text =
        std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let missing = removed(&base_text, &head_text);
    if missing.is_empty() {
        println!("no proved theorems removed against {base}");
        return Ok(true);
    }
    println!("{FILE}: theorems listed at {base} but not here:");
    for n in &missing {
        println!("  {n}");
    }
    eprintln!(
        "proved theorems removed against {base} (add the proved-removal-ok label if intended)"
    );
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: &str = "# comment\nBuiltins.A a_verified\nBuiltins.B b_verified  # trailing\n\n";

    #[test]
    fn names_skip_comments_and_blank_lines() {
        let n: Vec<String> = names(BASE).into_iter().collect();
        assert_eq!(n, ["a_verified", "b_verified"]);
        assert!(names("# Builtins.A a_verified\nlonely\n").is_empty());
    }

    #[test]
    fn unchanged_passes() {
        assert!(removed(BASE, BASE).is_empty());
    }

    #[test]
    fn removed_theorem_fails() {
        assert_eq!(removed(BASE, "Builtins.A a_verified\n"), ["b_verified"]);
    }

    #[test]
    fn commented_out_theorem_fails() {
        let head = "Builtins.A a_verified\n# Builtins.B b_verified\n";
        assert_eq!(removed(BASE, head), ["b_verified"]);
    }

    #[test]
    fn moved_theorem_passes() {
        assert!(removed(BASE, "Other.A a_verified\nOther.B b_verified\n").is_empty());
    }

    #[test]
    fn new_theorem_passes() {
        let head = format!("{BASE}Builtins.C c_verified\n");
        assert!(removed(BASE, &head).is_empty());
    }
}
