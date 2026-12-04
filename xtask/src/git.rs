//! The few `git` queries the tasks need, through the `git` command.

use std::{path::Path, process::Command};

fn git(root: &Path, args: &[&str]) -> Result<std::process::Output, String> {
    Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .map_err(|e| format!("cannot run git: {e}"))
}

/// Whether `rev` names a commit.
pub fn is_commit(root: &Path, rev: &str) -> Result<bool, String> {
    let rev = format!("{rev}^{{commit}}");
    Ok(git(root, &["rev-parse", "--verify", "--quiet", &rev])?
        .status
        .success())
}

/// `path` (relative to the repository root) at `rev`, or `None` if it does not
/// exist there.
pub fn show(root: &Path, rev: &str, path: &str) -> Result<Option<String>, String> {
    let spec = format!("{rev}:{path}");
    if !git(root, &["cat-file", "-e", &spec])?.status.success() {
        return Ok(None);
    }
    let out = git(root, &["show", &spec])?;
    if !out.status.success() {
        return Err(format!(
            "git show {spec}: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    String::from_utf8(out.stdout)
        .map(Some)
        .map_err(|_| format!("{spec} is not UTF-8"))
}

/// The files under `dir` at `rev`, as paths relative to the repository root.
pub fn ls_tree(root: &Path, rev: &str, dir: &str) -> Result<Vec<String>, String> {
    let out = git(
        root,
        &[
            "ls-tree",
            "-r",
            "--name-only",
            rev,
            "--",
            &format!("{dir}/"),
        ],
    )?;
    if !out.status.success() {
        return Err(format!(
            "git ls-tree {rev} {dir}: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(str::to_string)
        .collect())
}
