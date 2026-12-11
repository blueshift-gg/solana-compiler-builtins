//! Developer tasks, run as `cargo xtask <task>` from the repository root.
//! `cu-check` and `cu-diff`: see `cu.rs`; `proved-check`: see `proved.rs`;
//! `spec-diff`: see `specs.rs`;
//! `difftest`: the generic modes (regressions, generated cases and their
//! coverage gate) are `sbpf_lean_conformance` (the sbpf-lean dependency),
//! `--builtins` is `difftest.rs`; `extract` and `cu-bounds`: see `extract.rs`;
//! `proof-aid`: see `proof_aid.rs`; `verify-so`: see `verify_so.rs`;
//! `prove-so`: see `prove_so.rs`.
//! `libcall-probe`: see `libcall_probe.rs`.

mod cu;
mod difftest;
mod extract;
mod git;
mod lean_tree;
mod libcall_probe;
mod libcalls;
mod listing;
mod proof_aid;
mod prove_so;
mod proved;
mod specs;
mod verify_so;

use std::path::{Path, PathBuf};

const USAGE: &str = "usage: xtask cu-check <base-ref>
       xtask cu-diff [--markdown] <base-ref> [name...]
       xtask proved-check <base-ref>
       xtask spec-diff <base-ref>
       xtask libcall-check
       xtask libcall-probe
       xtask difftest [--cases N] [--seed S] [--jobs J] [--builtins] [--fuzz F]
                      [--regressions] [--require-jit] [--sbpf-run PATH] [--so PATH]
       xtask extract [--verify] [--so PATH] [--out DIR] [--sbpf-check PATH]
       xtask cu-bounds [--cu-bound PATH]
       xtask proof-aid <cfg|worst> ...
       xtask verify-so [--asm FILE] [--all] [--proved DIR] [--lean FILE [--namespace NS]] <program.so>
       xtask prove-so [--asm FILE] [--name NAME] [--only a,b] [--no-lake] [--rerun-same]
                      [--proved DIR] <program.so | Program.lean>

cu-check: fail if a CU baseline (program-test/cu/*.txt) of the working tree is worse
  than at <base-ref>: a scenario's CU rose, a scenario is missing (renamed or removed),
  or a baseline file is missing. New scenarios and new files do not count.

cu-diff: per scenario of program-test/cu/<name>.txt (default: every file on either
  side), `name base head delta` against <base-ref> (`new` / `removed` where a side
  is absent), the per-file sum (an absent side counts as 0) and `sum (common)`,
  the sum over the scenarios present on both sides
  --markdown      only the new, removed and changed scenarios and each such file's
                  sums, as Markdown tables (\"No changes.\" if none)

proved-check: fail if a theorem listed in lean/proved.txt at <base-ref> is no longer
  listed in the working tree (compared by name; new entries do not count)

spec-diff: fail if a builtin's spec in lean/specs.txt (`lake exe spec-print`) at <base-ref>
  changed or is gone in the working tree: its pre, post or writes (or a project definition
  they reach) or its cuBound; a lower constant cuBound alone passes (a stronger spec), and
  new builtins do not count. Prints every change and the project constants that changed

libcall-check: fail unless every function src/ exports (no_mangle) is a program-test
  builtin and back, and each has a Verified (harness bound) and a Correct
  (build-independent) theorem at its extracted entry (lean/CuBound.lean's specOf) that
  lean/proved.txt lists (see libcalls.rs)

libcall-probe: fail unless the libcalls the probe crate (libcall-probe/, built by
  `make libcall-probe`) calls are exactly the entries of docs/libcalls.md, less those
  marked `(not emitted)` (see libcall_probe.rs)

difftest:
  --cases N       generated cases (default 0 unless no other mode is given: 10000); with N > 0
                  the coverage sweep runs first, and the run fails unless the generated cases
                  cover every (opcode, edge class) pair of the target (sbpf-lean's
                  conformance/src/coverage.rs)
  --seed S        generator seed (default 1)
  --builtins      run every builtin scenario (+ memcpy's aborting calls, + F fuzz inputs, default 16) of the harness .so
  --regressions   run sbpf-lean's conformance/tests/regressions/**/*.json
  --sbpf-run PATH the model (default: sbpf-run in the sbpf-lean dependency of lean/,
                  .lake/build/bin/sbpf-run there; build it with `cd lean && lake build sbpf-run`)
  --require-jit   fail unless the JIT was available and compared on every case
  --so PATH       the harness (default program-test/target/bpfel-unknown-none/release/libprogram_test.so)

extract: write lean/Builtins/Generated/{Program,Entries}.lean from the harness .so
  --verify          write nothing; fail if the generated files are stale, then run every
                    non-fixed scenario of every builtin from its entry in the model
                    (sbpf-check) and the reference VM, and compare
  --out DIR         output directory (default lean/Builtins/Generated)
  --sbpf-check PATH the model (default lean/.lake/build/bin/sbpf-check)
  --so PATH         as for difftest

cu-bounds: every builtin's spec CU bound (lean/CuBound.lean) against its CU on each
  non-fixed scenario, called directly in the model, and the program-test/cu baseline;
  fails if a CU exceeds its bound (see extract.rs, `cu_bounds`)
  --cu-bound PATH   the model with bounds (default lean/.lake/build/bin/cu-bound)

proof-aid: build and run `lake exe proof-aid` (lean/ProofAid.lean) from the repository
  root: CFG and cut points, worst-input search (see
  CONTRIBUTING.md, \"Repairing proofs after a bytecode change\"); `--diff REV` with a
  commit uses that commit's lean/Builtins/Generated/

verify-so: find each libcall's proved body (lean/Builtins/Generated) in an sBPF v3
  program and report it as proved (a function there is the proved bytes, its calls
  landing on the proved callees), absent, or DIFFERENT (unproved: fails); warns on a
  memory syscall outside every libcall (see verify_so.rs for the matching and its limits)
  --asm FILE      the program's assembly listing (sbpf-linker --emit asm, as
                  scripts/sbpf-linker-asm.sh writes it to <program.so>.s): exact, each
                  libcall by name (the listing is checked against the .so first); a
                  copy is proved (the same bytes and callees) or DIFFERENT, and absent
                  only if no function has its name. Without it the check is best
                  effort: by likeness, and absent may be a copy it missed
  --all           also fail if a libcall is absent (a build that exports them all)
  --proved DIR    the proved text and entries (default lean/Builtins/Generated)
  --lean FILE     also write the program's text as a Lean `program` (as in
                  Builtins/Generated/Program.lean) to FILE, in namespace NS (default
                  Builtins.Example), to test or prove its own copies of the libcalls

prove-so: prove each of the program's copies of the libcalls (every function verify-so
  names a libcall, the proved ones included; without --asm also every function calling a
  memory syscall) against its libcall's semantics: write the program and one module per
  copy to lean/ProveSo/NAME/, stating `Correct program slot <name>Sem`, and build each with
  Lake. A copy of the proved code applies the builtin's `_correct_at`; another re-runs the
  builtin's own proof on the copy's code, then the libcall's template if it has one.
  Reports each copy as PROVED, FAILED (with Lean's first error) or unsupported (with the
  reason); fails unless every copy is proved. The input may be a program's Program.lean
  (verify-so --lean) instead of its .so (see prove_so.rs)
  --asm FILE      as for verify-so: the copies by name (exact); without it, best effort
  --name NAME     the Lean namespace ProveSo.NAME and directory (default: from the
                  file name, e.g. libfoo_bar.so -> LibfooBar)
  --only a,b      only these libcalls (registry names: memset, adddf3, ...)
  --no-lake       write the files, do not build them (a re-run needs Lake: not written)
  --rerun-same    re-run the builtin's proof on a copy of the proved code too (a test
                  of the re-run)
  --proved DIR    as for verify-so";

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
        Some("proved-check") => proved_check_main(&root, &args[1..]),
        Some("spec-diff") => spec_diff_main(&root, &args[1..]),
        Some("libcall-check") => libcall_check_main(&root, &args[1..]),
        Some("libcall-probe") => libcall_probe_main(&root, &args[1..]),
        Some("difftest") => difftest_main(&root, &args[1..]),
        Some("extract") => extract_main(&root, &args[1..]),
        Some("cu-bounds") => cu_bounds_main(&root, &args[1..]),
        Some("verify-so") => verify_so_main(&root, &args[1..]),
        Some("prove-so") => prove_so_main(&root, &args[1..]),
        Some("proof-aid") => match proof_aid::run(&root, &args[1..]) {
            Ok(code) => std::process::exit(code),
            Err(e) => {
                eprintln!("proof-aid: {e}");
                std::process::exit(2)
            }
        },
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

fn proved_check_main(root: &Path, args: &[String]) {
    let [base] = args else {
        usage_exit("proved-check takes one argument, the base ref")
    };
    require_commit(root, base);
    match proved::check_main(root, base) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("proved-check: {e}");
            std::process::exit(2)
        }
    }
}

fn spec_diff_main(root: &Path, args: &[String]) {
    let [base] = args else {
        usage_exit("spec-diff takes one argument, the base ref")
    };
    require_commit(root, base);
    match specs::check_main(root, base) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("spec-diff: {e}");
            std::process::exit(2)
        }
    }
}

fn libcall_check_main(root: &Path, args: &[String]) {
    if !args.is_empty() {
        usage_exit("libcall-check takes no arguments")
    }
    match libcalls::check_main(root) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("libcall-check: {e}");
            std::process::exit(2)
        }
    }
}

fn libcall_probe_main(root: &Path, args: &[String]) {
    if !args.is_empty() {
        usage_exit("libcall-probe takes no arguments")
    }
    match libcall_probe::check_main(root) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("libcall-probe: {e}");
            std::process::exit(2)
        }
    }
}

fn verify_so_main(root: &Path, args: &[String]) {
    let mut all = false;
    let mut proved = root.join("lean/Builtins/Generated");
    let mut so = None;
    let mut lean = None;
    let mut ns = String::from("Builtins.Example");
    let mut asm = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--all" => all = true,
            "--asm" => {
                asm = Some(PathBuf::from(
                    it.next()
                        .unwrap_or_else(|| usage_exit("--asm needs a value")),
                ))
            }
            "--lean" => {
                lean = Some(PathBuf::from(
                    it.next()
                        .unwrap_or_else(|| usage_exit("--lean needs a value")),
                ))
            }
            "--namespace" => {
                ns = it
                    .next()
                    .unwrap_or_else(|| usage_exit("--namespace needs a value"))
                    .clone()
            }
            "--proved" => {
                proved = PathBuf::from(
                    it.next()
                        .unwrap_or_else(|| usage_exit("--proved needs a value")),
                )
            }
            _ if a.starts_with('-') => usage_exit(&format!("unknown argument {a}")),
            _ if so.is_none() => so = Some(PathBuf::from(a)),
            _ => usage_exit("verify-so takes one .so"),
        }
    }
    let so = so.unwrap_or_else(|| usage_exit("verify-so needs a .so"));
    match verify_so::main(
        &so,
        asm.as_deref(),
        &proved,
        all,
        lean.as_deref().map(|f| (f, ns.as_str())),
    ) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("verify-so: {e}");
            std::process::exit(2)
        }
    }
}

fn prove_so_main(root: &Path, args: &[String]) {
    let mut o = prove_so::Options {
        so: PathBuf::new(),
        proved: root.join("lean/Builtins/Generated"),
        name: None,
        only: None,
        lake: true,
        asm: None,
        rerun_same: false,
    };
    let mut so = None;
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = |f: &str| {
            it.next()
                .unwrap_or_else(|| usage_exit(&format!("{f} needs a value")))
                .clone()
        };
        match a.as_str() {
            "--name" => o.name = Some(val("--name")),
            "--asm" => o.asm = Some(PathBuf::from(val("--asm"))),
            "--only" => o.only = Some(val("--only").split(',').map(String::from).collect()),
            "--proved" => o.proved = PathBuf::from(val("--proved")),
            "--no-lake" => o.lake = false,
            "--rerun-same" => o.rerun_same = true,
            _ if a.starts_with('-') => usage_exit(&format!("unknown argument {a}")),
            _ if so.is_none() => so = Some(PathBuf::from(a)),
            _ => usage_exit("prove-so takes one program"),
        }
    }
    o.so = so.unwrap_or_else(|| usage_exit("prove-so needs a program (.so or Program.lean)"));
    match prove_so::main(root, &o) {
        Ok(true) => {}
        Ok(false) => std::process::exit(1),
        Err(e) => {
            eprintln!("prove-so: {e}");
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

fn default_so(root: &Path) -> PathBuf {
    root.join("program-test/target/bpfel-unknown-none/release/libprogram_test.so")
}

fn extract_main(root: &Path, args: &[String]) {
    let mut verify = false;
    let mut so = default_so(root);
    let mut out = root.join("lean/Builtins/Generated");
    let mut sbpf_check = root.join("lean/.lake/build/bin/sbpf-check");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = || {
            it.next()
                .cloned()
                .unwrap_or_else(|| usage_exit(&format!("{a} needs a value")))
        };
        match a.as_str() {
            "--verify" => verify = true,
            "--so" => so = PathBuf::from(val()),
            "--out" => out = PathBuf::from(val()),
            "--sbpf-check" => sbpf_check = PathBuf::from(val()),
            _ => usage_exit(&format!("unknown argument {a}")),
        }
    }
    let ok = if verify {
        extract::verify(&so, &out, &sbpf_check)
    } else {
        extract::extract(&so, &out)
    };
    if let Err(e) = ok {
        eprintln!("extract: FAILED\n{e}");
        std::process::exit(1);
    }
}

fn cu_bounds_main(root: &Path, args: &[String]) {
    let mut exe = root.join("lean/.lake/build/bin/cu-bound");
    let mut it = args.iter();
    while let Some(a) = it.next() {
        match a.as_str() {
            "--cu-bound" => {
                exe = PathBuf::from(
                    it.next()
                        .unwrap_or_else(|| usage_exit("--cu-bound needs a value")),
                )
            }
            _ => usage_exit(&format!("unknown argument {a}")),
        }
    }
    if let Err(e) = extract::cu_bounds(
        &root.join("program-test/cu"),
        &root.join("lean/proved.txt"),
        &exe,
    ) {
        eprintln!("cu-bounds: FAILED\n{e}");
        std::process::exit(1);
    }
}

/// The sbpf-lean Lake dependency of lean/ (lean/lake-manifest.json): its
/// `dir` for a path dependency, else `<packagesDir>/sbpf-lean`.
fn sbpf_lean_dir(root: &Path) -> Result<PathBuf, String> {
    let lean = root.join("lean");
    let path = lean.join("lake-manifest.json");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let m: serde_json::Value =
        serde_json::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let name = |v: &serde_json::Value| {
        v["name"]
            .as_str()
            .map(|n| n.trim_matches(|c| c == '«' || c == '»').to_string())
    };
    let pkg = m["packages"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|p| name(p).as_deref() == Some("sbpf-lean"))
        .ok_or_else(|| format!("{}: no sbpf-lean package", path.display()))?;
    let dir = match (pkg["type"].as_str(), pkg["dir"].as_str()) {
        (Some("path"), Some(dir)) => lean.join(dir),
        _ => lean
            .join(m["packagesDir"].as_str().unwrap_or(".lake/packages"))
            .join("sbpf-lean"),
    };
    Ok(dir.canonicalize().unwrap_or(dir))
}

fn difftest_main(root: &Path, args: &[String]) {
    use sbpf_lean_conformance::run;
    let dep = sbpf_lean_dir(root).unwrap_or_else(|e| {
        eprintln!("difftest: {e}");
        std::process::exit(2)
    });
    let mut cases: Option<u64> = None;
    let mut builtins = false;
    let mut regressions = false;
    let mut require_jit = false;
    let mut fuzz = 16usize;
    let mut so = default_so(root);
    let mut o = run::Options {
        cases: 0,
        seed: 1,
        jobs: std::thread::available_parallelism().map_or(4, |n| n.get()),
        regressions: None,
        sbpf_run: dep.join(".lake/build/bin/sbpf-run"),
        // The opcode table of the model sbpf-run is built from (lean/'s Lake
        // dependency), against the coverage target of xtask's Cargo dependency.
        isa: dep.join("Sbpf/Isa.lean"),
        failures: root.join("xtask/target/difftest-failures"),
    };
    let mut it = args.iter();
    while let Some(a) = it.next() {
        let mut val = || {
            it.next()
                .cloned()
                .unwrap_or_else(|| usage_exit(&format!("{a} needs a value")))
        };
        match a.as_str() {
            "--cases" => cases = Some(val().parse().expect("--cases")),
            "--seed" => o.seed = val().parse().expect("--seed"),
            "--jobs" => o.jobs = val().parse().expect("--jobs"),
            "--fuzz" => fuzz = val().parse().expect("--fuzz"),
            "--builtins" => builtins = true,
            "--regressions" => regressions = true,
            "--require-jit" => require_jit = true,
            "--sbpf-run" => o.sbpf_run = PathBuf::from(val()),
            "--so" => so = PathBuf::from(val()),
            _ => usage_exit(&format!("unknown argument {a}")),
        }
    }
    o.cases = cases.unwrap_or(if builtins || regressions { 0 } else { 10_000 });
    o.regressions = regressions.then(sbpf_lean_conformance::regressions_dir);
    run::banner();
    let mut ok = run::generic(&o);
    if builtins {
        let (s, base_ok) =
            difftest::builtins(&o.sbpf_run, &so, &root.join("program-test/cu"), fuzz);
        ok &= s.report("builtins") && base_ok;
        s.save_failures(&o.failures);
    }
    ok &= run::jit_check(require_jit);
    run::finish(ok);
}
