//! `proof-aid`: build and run `lake exe proof-aid` (`lean/ProofAid.lean`) from the
//! repository root, so that the paths it takes are relative to the root.
//!
//! One convenience on top: `--diff REV`, where `REV` is a commit rather than a file,
//! is replaced by that commit's `lean/Builtins/Generated/Program.lean`, written with
//! its `Entries.lean` (which gives the old entries) under `lean/.lake/proof-aid/REV/`.

use std::{path::Path, process::Command};

use crate::git;

pub fn run(root: &Path, args: &[String]) -> Result<i32, String> {
    let lean = root.join("lean");
    let built = Command::new("lake")
        .args(["build", "proof-aid"])
        .current_dir(&lean)
        .status()
        .map_err(|e| format!("cannot run lake: {e}"))?;
    if !built.success() {
        return Err("lake build proof-aid failed".into());
    }
    let mut args = args.to_vec();
    if let Some(i) = args.iter().position(|a| a == "--diff") {
        let Some(rev) = args.get(i + 1).cloned() else {
            return Err("--diff needs a value".into());
        };
        if !root.join(&rev).exists() && !Path::new(&rev).exists() {
            if !git::is_commit(root, &rev)? {
                return Err(format!("--diff {rev}: neither a file nor a commit"));
            }
            let safe: String = rev
                .chars()
                .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
                .collect();
            let dir = lean.join(".lake/proof-aid").join(safe);
            std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            for f in ["Program.lean", "Entries.lean"] {
                let path = format!("lean/Builtins/Generated/{f}");
                let Some(text) = git::show(root, &rev, &path)? else {
                    return Err(format!("{path} does not exist at {rev}"));
                };
                std::fs::write(dir.join(f), text).map_err(|e| format!("{f}: {e}"))?;
            }
            args[i + 1] = dir.join("Program.lean").display().to_string();
        }
    }
    let status = Command::new(lean.join(".lake/build/bin/proof-aid"))
        .args(&args)
        .current_dir(root)
        .status()
        .map_err(|e| format!("cannot run proof-aid: {e}"))?;
    Ok(status.code().unwrap_or(1))
}
