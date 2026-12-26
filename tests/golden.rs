//! Golden tests (SPEC §12).
//!
//! Compiler tests (parse, check, types, stage, run, stress, complete, json) use
//! `ckc` directly: its code in this process, or this build's binary. Tests of
//! the tools written in Checkers (fmt, tool, doc, lsp) use `checkers`.
//!
//! Every diagnostic must name declarations through marks (§6 rule 8): a
//! name given without one fails the case (in this process, or reported by
//! `ckc` with `CHECKERS_NAME_CHECK=1`).
//!
//! tests/parse/NAME.ck  → NAME.out is the syntax tree, followed by any diagnostics.
//! tests/check/NAME.ck  → NAME.out is the parse + lint report.
//! tests/types/NAME.ck  → NAME.out is the full report (type checking included).
//! tests/stage/NAME.ck  → NAME.out is each function as compiled (`ckc stage`), or the
//!                         report if checking fails (SPEC §8.9).
//! tests/run/NAME.args  → build the program named on its first line with the
//!                         `ckc` binary (`ckc build`) and run the executable
//!                         with CHECKERS_THREADS=1 (SPEC §13.6); NAME.out is
//!                         what the build printed, then the program's stdout,
//!                         stderr and exit code (or the build's, if it fails),
//!                         with the environment variables NAME.env sets
//!                         (`VAR=value` lines). Every .ck file in tests/run/
//!                         is some case's program: modules they import go in
//!                         subdirectories.
//! tests/stress/NAME.args → as a run test, but with 8 threads, several times
//!                         (CHECKERS_STRESS_RUNS, default 10): one executable,
//!                         each run in a fresh process; stdout lines are
//!                         compared sorted, since behaviours that share no cown
//!                         may print in any order (SPEC §13.5, #566, #559).
//!                         Every .ck file in tests/stress/ is some case's program.
//! tests/complete/NAME.ck → each `‸` in it is a cursor: NAME.out is what
//!                         `ckc complete` offers there (§15.5, #626), readably.
//! tests/json/NAME.ck   → NAME.out is `ckc check --json` on it (§15.5), with
//!                         NAME.overlay (a JSON object, paths relative to the
//!                         repository) as `--overlay` if there is one; the
//!                         repository's path is shown as `$ROOT`.
//! tests/corpus/NAME.ck → NAME.out is `ckc check` on it with CHECKERS_SMT_CORPUS
//!                         (§7.2): the report, the entries written, then each
//!                         query of module NAME and Z3's answer, in name order.
//! tests/fmt/NAME.ck    → NAME.out is `checkers fmt -` on it: stdout, stderr, exit code
//!                         (`checkers` is built from tools/checkers.ck with `ckc build`).
//! tests/tool/NAME.args → each line runs `checkers` with those arguments (`ckc` is
//!                         this build's), or, if it starts with `ckc `, this build's
//!                         `ckc` with the rest, after any `VAR=value` words, which set
//!                         those variables for it; NAME.out is their output.
//!                         `$TMP` in an argument is a directory of the case's own,
//!                         outside the repository and removed after it (for files a
//!                         command writes); it is shown as `$TMP`, in the output too.
//! tests/doc/NAME/     → a package (`.ck` files): NAME.out is `ckc doc` on each
//!                         file, then every page `checkers doc` writes for it
//!                         (with a checkers.json, `checkers doc .` run in NAME/);
//!                         with an index.md, a site: every file `checkers site`
//!                         writes (§15.6).
//! tests/lsp/NAME.session → a session with `checkers lsp` (§15.5), run in tests/lsp:
//!                         `> JSON` sends a message (`$ROOT` is the repository,
//!                         `$TEXT(file)` a file's text as a JSON string), `< N`
//!                         waits for N more messages; NAME.out is every message
//!                         received, in order, and the exit code. A session
//!                         waits for each check's diagnostics (a message per
//!                         phase with any) before its next request: they arrive
//!                         whenever the check gets to them, and the server
//!                         sends nothing after answering `shutdown`.
//! tools/, examples/, bench/, stdlib/, smt/, tests/{types,run,stage,stress}: every .ck file must be
//!                         formatted; every .ck file in the repository must format to a
//!                         fixed point with the same syntax tree (#588).
//! stdlib/**/*.ck → each, checked by itself, must give no errors and no warnings
//!                         (case `stdlib/NAME`).
//! examples/*.ck, bench/*.ck → must check with no errors and no warnings; those
//!                         with a `main` are compiled with CHECKERS_RESIDUAL_CHECK=1, as
//!                         are tools/checkers.ck and every run and stress case (§8.9).
//! smt/*.ck             → the solver package (#72): each module, its command `main.ck`
//!                         too, checks with no errors and no warnings.
//! tests/smt/NAME.smt2  → NAME.out is what `smt/main.ck parse` writes for it: the
//!                         query written back, or the error reading it (line and column).
//! tests/smt/why/NAME.smt2 → NAME.out is what `smt/main.ck why` writes for it: our
//!                         answer with its refutation's size, or why we gave up.
//! tests/smt/clauses/NAME.smt2 → NAME.out is what `smt/main.ck clauses` writes for it:
//!                         the clauses `solve` searches, as DIMACS.
//! tests/smt/models/corpus/ → tests/smt/models/models.out is what `smt/main.ck models
//!                         --terminating` writes for it: every file accounted for.
//! tests/smt/model/NAME.smt2 → NAME.out is what `smt/main.ck model NAME.smt2 NAME.z3`
//!                         writes (with `--terminating`, but for `unmarked_*`): each assertion in
//!                         the model of Z3's answer NAME.z3
//!                         (written by `scripts/smt-model-answers.sh`, which asks Z3).
//! tests/smt/args/not_utf8.out → what `smt/main.ck` writes for an argument that
//!                         isn't UTF-8 (Unix only).
//! site/*.md, README.md, the standard library's documentation → `checkers site`
//!                         and `checkers doc` give no warnings: links resolve, code
//!                         blocks compile and run (#642).
//!
//! Each case is a test of its own (libtest-mimic), named by its file under
//! tests/ without the extension (`types/fun_eq_domain`, `run/size`,
//! `doc/literate`), or by what it checks: `examples/NAME` and `bench/NAME`
//! (clean), `compiled/examples/NAME`, `compiled/bench/NAME` and
//! `compiled/tools/checkers` (built with CHECKERS_RESIDUAL_CHECK=1),
//! `built/NAME` (an executable run), `tools/checkers` (clean), `stdlib` (its
//! proofs), `literate/site`, `literate/README`, `literate/stdlib`,
//! `programs/run` and `programs/stress` (every program is some case's), and
//! `formatted/PATH` (a .ck file's formatting). So the standard test arguments
//! select them:
//!
//!     cargo test --release --test golden -- types/fun_eq      # names containing it
//!     cargo test --release --test golden -- --exact run/size  # that one
//!     cargo test --release --test golden -- --list            # every case
//!
//! `--skip`, `--test-threads` (or RUST_TEST_THREADS; default: one per core)
//! and `--ignored` work too. A filter matches `formatted/tests/types/…` too,
//! which runs `checkers`; `--skip formatted/` leaves those out. The cases run
//! in parallel, the longest first. `checkers` is built once per run, by the
//! first selected case that runs it; the others wait for it. Each `ckc` the cases
//! start proves its own modules from scratch (CHECKERS_NO_CACHE) and shares the
//! standard library's proofs with the others: one directory per run
//! (CHECKERS_STD_CACHE, for the tests only). Each checks its file from the
//! state of its loaded imports written and read back (CHECKERS_ELAB_ROUNDTRIP,
//! for the tests only), as a check reusing it would.
//!
//! A case's output depends on nothing another case, or an earlier run, left
//! behind. A case that runs a program (run, stress), `checkers` commands
//! (tool, doc, lsp) or a page's code blocks (literate) does so in a copy of
//! the parts of the repository it reads (`copy_of`), made for it and removed
//! after it: what it writes there, `.checkers/` included (`checkers test` keeps
//! failures in it, and tries them first the next time), is its own. The
//! commands of one tool case share its copy, in order. The copy has nothing
//! an earlier command left in the repository: no hidden entry, no `*.tmp`.
//! The other cases only read the repository. Everything the run writes is in
//! one new directory (`run_dir`), except the `.out` files UPDATE_GOLDEN=1
//! rewrites and the programs of pages' code blocks, which `checkers doc` and
//! `checkers site` write in /tmp/checkers-samples, building each again before
//! running it.
//!
//! `UPDATE_GOLDEN=1 cargo test --test golden` rewrites the .out files (of the
//! selected cases only, given a filter).

use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use libtest_mimic::{Arguments, Trial};

fn files_with(dir: &Path, ext: &str) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("read {}: {e}", dir.display()))
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == ext))
        .collect();
    v.sort();
    v
}

fn ck_files(dir: &Path) -> Vec<PathBuf> {
    files_with(dir, "ck")
}

/// A run or stress case's program, built by the `ckc` binary (`ckc build`)
/// in the case's directory: the executable, unless the build failed, and
/// what the build printed.
struct Built {
    exe: Option<PathBuf>,
    output: std::process::Output,
    _dir: RemovedDir,
}

fn build_case(args_path: &Path) -> Built {
    let spec = fs::read_to_string(args_path).unwrap();
    let program = spec.lines().next().unwrap_or_default();
    let vars = fs::read_to_string(args_path.with_extension("env")).unwrap_or_default();
    let dir = args_path.parent().unwrap();
    let kind = dir.file_name().unwrap().to_string_lossy();
    let name = args_path.file_stem().unwrap().to_string_lossy();
    // Named as its file is, in a directory of the case's own: a program
    // may show its own path's last part (`env.executable`).
    let dir_built = own_dir(&format!("{kind}-{name}-built"));
    let exe = dir_built.0.join(Path::new(program).file_stem().unwrap());
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"))
        .env("CHECKERS_NO_CACHE", "1")
        .env("CHECKERS_NAME_CHECK", "1")
        // Every operation on values known when compiling is computed then
        // (§8.9): checked for each program built.
        .env("CHECKERS_RESIDUAL_CHECK", "1")
        .envs(vars.lines().filter_map(|l| l.split_once('=')))
        .args(["build", program, "-o"])
        .arg(&exe)
        .current_dir(dir)
        .output()
        .expect("run ckc build");
    Built { exe: output.status.success().then_some(exe), output, _dir: dir_built }
}

/// Run a case's built program with `threads` threads, in a fresh process and
/// a fresh copy of the case's directory (and of tests/commonmark, whose files
/// a run case reads): what the build printed, then what the program did (or
/// only the build's output, if it failed).
fn run_case(args_path: &Path, threads: usize, built: &Built) -> String {
    let Some(exe) = &built.exe else { return shown(&built.output) };
    let spec = fs::read_to_string(args_path).unwrap();
    let stdin = fs::read(args_path.with_extension("in")).unwrap_or_default();
    // `NAME.env`: a variable to set on each line, `NAME=VALUE`.
    let vars = fs::read_to_string(args_path.with_extension("env")).unwrap_or_default();
    let dir = args_path.parent().unwrap().strip_prefix(ROOT).unwrap().to_str().unwrap();
    let name = args_path.file_stem().unwrap().to_string_lossy();
    let copy = copy_of(&format!("{}-{name}", dir.replace('/', "-")), &[dir, "tests/commonmark"]);
    let mut child = std::process::Command::new(exe)
        .envs(vars.lines().filter_map(|l| l.split_once('=')))
        // Override any thread count inherited from the environment.
        .env("CHECKERS_THREADS", threads.to_string())
        .args(spec.lines().skip(1))
        .current_dir(copy.0.join(dir))
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("run the program");
    child.stdin.take().unwrap().write_all(&stdin).unwrap();
    let mut out = child.wait_with_output().unwrap();
    out.stdout.splice(..0, built.output.stdout.iter().copied());
    out.stderr.splice(..0, built.output.stderr.iter().copied());
    shown(&out)
}

/// A process's output, as run tests show it.
fn shown(out: &std::process::Output) -> String {
    format!(
        "-- stdout\n{}-- stderr\n{}-- exit {}\n",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
        out.status.code().unwrap_or(-1)
    )
}

/// Run `exe` with `args` and `stdin`.
fn run_with(exe: &Path, args: &[&str], stdin: &[u8], dir: &Path) -> std::process::Output {
    run_with_vars(exe, args, stdin, dir, &[])
}

/// `run_with`, with environment variables `vars` set too.
fn run_with_vars(exe: &Path, args: &[&str], stdin: &[u8], dir: &Path, vars: &[(&str, &str)]) -> std::process::Output {
    let args: Vec<&std::ffi::OsStr> = args.iter().map(std::ffi::OsStr::new).collect();
    run_with_os(exe, &args, stdin, dir, vars)
}

/// `run_with_vars`, with `args` that need not be UTF-8.
fn run_with_os(exe: &Path, args: &[&std::ffi::OsStr], stdin: &[u8], dir: &Path, vars: &[(&str, &str)]) -> std::process::Output {
    let mut child = std::process::Command::new(exe)
        .args(args)
        .envs(vars.iter().copied())
        .env("CKC", env!("CARGO_BIN_EXE_ckc"))
        .env("CHECKERS_NO_CACHE", "1")
        .env("CHECKERS_NAME_CHECK", "1")
        .env("CHECKERS_THREADS", "1")
        .current_dir(dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("run checkers");
    child.stdin.take().unwrap().write_all(stdin).unwrap();
    child.wait_with_output().unwrap()
}

/// Run `exe` with `args` in directory `dir` of the copy `copy`, whose
/// standard library is the one used.
fn run_in(copy: &RemovedDir, dir: &str, exe: &Path, args: &[&str], vars: &[(&str, &str)]) -> std::process::Output {
    let std = copy.0.join("stdlib");
    let vars: Vec<(&str, &str)> = std::iter::once(("CHECKERS_STD", std.to_str().unwrap())).chain(vars.iter().copied()).collect();
    run_with_vars(exe, args, b"", &copy.0.join(dir), &vars)
}

fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o += "\\\"",
            '\\' => o += "\\\\",
            '\n' => o += "\\n",
            c if (c as u32) < 0x20 => o += &format!("\\u{:04x}", c as u32),
            c => o.push(c),
        }
    }
    o + "\""
}

/// A `ckc complete` line, readably: the range replaced, then each candidate
/// as its label, class and the first line of its detail.
fn complete_line(l: &str) -> String {
    let field = |k: &str| -> Option<String> {
        let key = format!("\"{k}\":");
        let i = l.find(&key)? + key.len();
        let rest = &l[i..];
        if rest.starts_with("null") {
            return None;
        }
        if let Some(r) = rest.strip_prefix('"') {
            let mut out = String::new();
            let mut chars = r.chars();
            while let Some(c) = chars.next() {
                match c {
                    '"' => break,
                    '\\' => match chars.next() {
                        Some('n') => out.push('\n'),
                        Some(c) => out.push(c),
                        None => break,
                    },
                    c => out.push(c),
                }
            }
            return Some(out);
        }
        Some(rest.split([',', '}']).next().unwrap_or("").to_string())
    };
    match field("kind").as_deref() {
        Some("complete") => {
            let span = |k: &str| {
                let key = format!("\"{k}\":[");
                let i = l.find(&key).unwrap() + key.len();
                let v: Vec<usize> = l[i..].split(']').next().unwrap().split(',').map(|n| n.parse::<usize>().unwrap() + 1).collect();
                format!("{}:{}", v[0], v[1])
            };
            format!("replaces {}-{}\n", span("start"), span("end"))
        }
        Some("candidate") => {
            let detail = field("detail").unwrap_or_default();
            let detail = detail.lines().next().unwrap_or("");
            let doc = if field("doc").is_some() { "  (documented)" } else { "" };
            format!("  {:<18} {:<15} {detail}{doc}\n", field("label").unwrap_or_default(), field("class").unwrap_or_default())
        }
        Some("done") => String::new(),
        _ => format!("{l}\n"),
    }
}

fn compare(root: &Path, out_path: &Path, actual: &str, update: bool, failures: &mut Vec<String>) {
    compare_as(root, out_path, out_path, actual, update, failures);
}

/// `compare`, the test named by another of its files (`named`) in a failure.
fn compare_as(root: &Path, named: &Path, out_path: &Path, actual: &str, update: bool, failures: &mut Vec<String>) {
    let expected = fs::read_to_string(out_path).unwrap_or_default();
    if actual != expected {
        if update {
            fs::write(out_path, actual).unwrap();
            println!("updated {}", out_path.strip_prefix(root).unwrap().display());
        } else {
            failures.push(format!(
                "── {} ──\n--- expected\n{expected}\n--- actual\n{actual}",
                named.strip_prefix(root).unwrap().display()
            ));
        }
    }
}

/// Every `.ck` file under `dir`, recursively.
fn ck_tree(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = rd.map(|e| e.unwrap().path()).collect();
    paths.sort();
    for p in paths {
        if p.is_dir() {
            ck_tree(&p, out);
        } else if p.extension().is_some_and(|x| x == "ck") {
            out.push(p);
        }
    }
}

/// The syntax tree, if the file parses.
fn tree(name: &str, text: &str) -> Option<String> {
    let c = checkers::parse_only(name, text);
    c.diags.is_empty().then(|| checkers::syntax::print::module(&c.module))
}

/// What the run writes, except `.out` files: a directory made by it, so that
/// nothing is left in it from another run, which may have had this process's
/// id. Removed, with everything in it, when the run is done.
fn run_dir() -> &'static Path {
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    DIR.get_or_init(|| {
        let id = std::process::id();
        for n in 0.. {
            let dir = std::env::temp_dir().join(format!("checkers-golden-{id}-{n}"));
            match fs::create_dir(&dir) {
                // As a program run in it sees it, links resolved.
                Ok(()) => return dir.canonicalize().unwrap(),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
                Err(e) => panic!("create {}: {e}", dir.display()),
            }
        }
        unreachable!()
    })
}

/// A new, empty directory for a case, in the run's.
fn own_dir(name: &str) -> RemovedDir {
    let dir = run_dir().join(name);
    fs::create_dir(&dir).unwrap_or_else(|e| panic!("create {}: {e}", dir.display()));
    RemovedDir(dir)
}

/// A copy of `parts` of the repository (files or directories, by their paths
/// in it), at the same paths in a directory of the case's own: where it runs
/// what may write files, or keep some in `.checkers/`.
fn copy_of(name: &str, parts: &[&str]) -> RemovedDir {
    copy_from(Path::new(ROOT), name, parts)
}

/// `copy_of`, of the repository at `root`.
fn copy_from(root: &Path, name: &str, parts: &[&str]) -> RemovedDir {
    let copy = own_dir(name);
    for part in parts {
        let to = copy.0.join(part);
        fs::create_dir_all(to.parent().unwrap()).unwrap();
        copy_sources(&root.join(part), &to);
    }
    copy
}

/// Copy `from` to `to`, a directory with everything in it but what commands
/// run in it leave: hidden entries (`.checkers/`) and `*.tmp`, the files the
/// run cases' programs write (tests/run/.gitignore).
fn copy_sources(from: &Path, to: &Path) {
    if !from.is_dir() {
        fs::copy(from, to).unwrap_or_else(|e| panic!("copy {}: {e}", from.display()));
        return;
    }
    fs::create_dir(to).unwrap_or_else(|e| panic!("create {}: {e}", to.display()));
    for entry in fs::read_dir(from).unwrap() {
        let name = entry.unwrap().file_name();
        let text = name.to_string_lossy();
        if !text.starts_with('.') && !text.ends_with(".tmp") {
            copy_sources(&from.join(&name), &to.join(&name));
        }
    }
}

/// The build tool (M11, #586), built from tools/checkers.ck once per run, by
/// the first case that needs it; the others that need it wait for it.
static TOOL: std::sync::OnceLock<Result<PathBuf, String>> = std::sync::OnceLock::new();

/// `checkers`, built if no case has built it yet; its build's errors if it fails.
fn tool() -> Result<&'static Path, &'static str> {
    let built = TOOL.get_or_init(|| {
        let exe = run_dir().join("checkers");
        let built = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"))
            .env("CHECKERS_NO_CACHE", "1")
            .env("CHECKERS_NAME_CHECK", "1")
            .env("CHECKERS_RESIDUAL_CHECK", "1")
            .args(["build", "tools/checkers.ck", "-o"])
            .arg(&exe)
            .current_dir(ROOT)
            .output()
            .expect("run ckc build");
        if built.status.success() {
            Ok(exe)
        } else {
            Err(format!("── build tools/checkers.ck ──\n{}", String::from_utf8_lossy(&built.stderr)))
        }
    });
    built.as_ref().map(|p| p.as_path()).map_err(|e| e.as_str())
}

fn fmt(exe: &Path, text: &[u8], root: &Path) -> std::process::Output {
    run_with(exe, &["fmt", "-"], text, root)
}

/// A `tests/doc/NAME/` case (§15.6).
fn doc_case(exe: &Path, root: &Path, doc_dir: &Path, case: &Path, update: bool) -> Vec<String> {
    let mut failures = Vec::new();
    let name = case.file_name().unwrap().to_string_lossy().to_string();
    let rel = case.strip_prefix(root).unwrap().display().to_string();
    let copy = copy_of(&format!("doc-{name}"), &["tests/doc", "stdlib"]);
    let tmp = own_dir(&format!("doc-{name}-out"));
    let out = tmp.0.join("out");
    let out_s = out.display().to_string();
    let mut actual = String::new();
    // A package with a manifest is documented from its own directory,
    // as `.`, and named by its manifest.
    let named = case.join("checkers.json").exists();
    let result = if case.join("index.md").exists() {
        run_in(&copy, "", exe, &["site", &rel, "-o", &out_s], &[])
    } else {
        let mut sources = Vec::new();
        ck_tree(case, &mut sources);
        for src in sources {
            let src_rel = src.strip_prefix(root).unwrap().display().to_string();
            let o = run_in(&copy, "", Path::new(env!("CARGO_BIN_EXE_ckc")), &["doc", &src_rel], &[]);
            actual += &format!("$ ckc doc {src_rel}\n{}", shown(&o));
        }
        if named {
            run_in(&copy, &rel, exe, &["doc", ".", "-o", &out_s], &[])
        } else {
            run_in(&copy, "", exe, &["doc", &rel, "-o", &out_s, "--name", &name], &[])
        }
    };
    let command = if case.join("index.md").exists() {
        format!("site {rel} -o OUT")
    } else if named {
        format!("doc . -o OUT  (in {rel})")
    } else {
        format!("doc {rel} -o OUT")
    };
    actual += &format!("$ checkers {command}\n{}", shown(&result));
    let mut written = Vec::new();
    let mut stack = vec![out.clone()];
    while let Some(d) = stack.pop() {
        for e in fs::read_dir(&d).into_iter().flatten() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else {
                written.push(p);
            }
        }
    }
    written.sort();
    for p in written {
        let text = fs::read_to_string(&p).unwrap();
        actual += &format!("== OUT/{}\n{text}", p.strip_prefix(&out).unwrap().display());
    }
    compare(root, &doc_dir.join(format!("{name}.out")), &actual.replace(&out_s, "OUT"), update, &mut failures);
    failures
}

/// What the commands of a tests/tool/NAME.args give, run in order in a copy
/// of the repository at `root`: of tests/ (a command may name a file of any
/// kind of case), examples/ and stdlib/.
fn tool_case(exe: &Path, root: &Path, path: &Path) -> String {
    let mut actual = String::new();
    let name = path.file_stem().unwrap().to_string_lossy();
    let copy = copy_from(root, &format!("tool-{name}"), &["tests", "examples", "stdlib"]);
    let tmp = own_dir(&format!("tool-{name}-tmp"));
    let tmp_text = tmp.0.display().to_string();
    for line in fs::read_to_string(path).unwrap().lines() {
        // Leading `VAR=value` words set variables for the command.
        let mut vars = Vec::new();
        let mut cmd = line;
        while let Some((word, rest)) = cmd.split_once(' ') {
            match word.split_once('=') {
                Some((k, v)) if !k.is_empty() && k.chars().all(|c| c.is_ascii_uppercase() || c == '_') => {
                    vars.push((k, v));
                    cmd = rest;
                }
                _ => break,
            }
        }
        let (tool, rest) = match cmd.strip_prefix("ckc ") {
            Some(rest) => ("ckc", rest),
            None => ("checkers", cmd),
        };
        let program = if tool == "ckc" { Path::new(env!("CARGO_BIN_EXE_ckc")) } else { exe };
        let args: Vec<String> = rest.split_whitespace().map(|a| a.replace("$TMP", &tmp_text)).collect();
        let args: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
        let set = line[..line.len() - cmd.len()].trim_end();
        let echo = if set.is_empty() { format!("{tool} {rest}") } else { format!("{set} {tool} {rest}") };
        actual += &format!("$ {echo}\n{}", shown(&run_in(&copy, "", program, &args, &vars)).replace(&tmp_text, "$TMP"));
    }
    actual
}

/// A tool case gives the same output whatever ran in the repository before
/// it. In a small repository of this case's own, a failing test's failure is
/// kept from a run with another seed: run there again, the test shows the
/// kept failure's seed; as a tool case, its own.
fn clean_tool_case(exe: &Path) -> Vec<String> {
    const TEST: &str = "module fails\n\ntest small n -> ok : n~Nat, ok~Bool, ok\n    n < 5\n";
    let repository = copy_of("clean-repository", &["stdlib"]);
    for dir in ["tests/tool", "examples"] {
        fs::create_dir_all(repository.0.join(dir)).unwrap();
    }
    fs::write(repository.0.join("tests/tool/fails.ck"), TEST).unwrap();
    fs::write(repository.0.join("tests/tool/left.tmp"), "").unwrap();
    let args = repository.0.join("tests/tool/fails.args");
    fs::write(&args, "test --seed 1 tests/tool/fails.ck\n").unwrap();
    let mut failures = Vec::new();
    let mut expect = |what: &str, seed: &str, output: String| {
        if !output.contains(&format!("      seed:  {seed}\n")) {
            failures.push(format!("── {what} must fail with seed {seed} ──\n{output}"));
        }
    };
    for (what, given) in [("the test", "2"), ("the test after a kept failure", "1")] {
        expect(what, "2", shown(&run_in(&repository, "", exe, &["test", "--seed", given, "tests/tool/fails.ck"], &[])));
    }
    expect("the tool case", "1", tool_case(exe, &repository.0, &args));
    let copy = copy_from(&repository.0, "clean-copy", &["tests/tool"]);
    let mut left: Vec<_> = fs::read_dir(copy.0.join("tests/tool")).unwrap().map(|e| e.unwrap().file_name()).collect();
    left.sort();
    if left != ["fails.args", "fails.ck"] {
        failures.push(format!("── a case's copy must have only its sources ──\n{left:?}"));
    }
    failures
}

/// One `.ck` file of the repository: formatting it twice changes nothing
/// more, keeps its syntax tree, and, where the repository must be
/// formatted, changes nothing at all.
fn formatted(exe: &Path, root: &Path, path: &Path) -> Vec<String> {
    const FORMATTED: [&str; 9] = ["tools", "examples", "bench", "stdlib", "smt", "tests/types", "tests/run", "tests/stage", "tests/stress"];
    let mut failures = Vec::new();
    let rel = path.strip_prefix(root).unwrap();
    let name = rel.display().to_string();
    let text = fs::read(path).unwrap();
    let once = fmt(exe, &text, root);
    if !once.status.success() {
        return failures; // not lexically valid: tests/check has such files on purpose
    }
    let twice = fmt(exe, &once.stdout, root);
    if twice.stdout != once.stdout {
        failures.push(format!("── formatting {name} twice changes it ──"));
    }
    let (a, b) = (String::from_utf8_lossy(&text), String::from_utf8_lossy(&once.stdout));
    if let Some(t) = tree(&name, &a) {
        if tree(&name, &b).as_ref() != Some(&t) {
            failures.push(format!("── formatting {name} changes its syntax tree ──\n{b}"));
        }
    }
    if FORMATTED.iter().any(|d| rel.starts_with(d)) && once.stdout != text {
        failures.push(format!("── {name} is not formatted (`checkers fmt {name}`) ──"));
    }
    failures
}

/// The site (0), the README (1) or the standard library's documentation (2):
/// no warnings (#642 e).
fn literate_clean(exe: &Path, which: usize, what: &str) -> Vec<String> {
    let copy = copy_of(&format!("literate-{which}"), &["site", "README.md", "stdlib"]);
    let tmp = own_dir(&format!("literate-{which}-out"));
    let out = tmp.0.join("out").display().to_string();
    let args: Vec<String> = match which {
        0 => vec!["site".into(), "site".into(), "-o".into(), out],
        1 => {
            fs::create_dir(tmp.0.join("readme")).unwrap();
            fs::copy(copy.0.join("README.md"), tmp.0.join("readme").join("index.md")).unwrap();
            vec!["site".into(), tmp.0.join("readme").display().to_string(), "-o".into(), out]
        }
        _ => vec!["doc".into(), "stdlib".into(), "-o".into(), out, "--name".into(), "std".into()],
    };
    let args: Vec<&str> = args.iter().map(|a| a.as_str()).collect();
    let o = run_in(&copy, "", exe, &args, &[]);
    if !o.status.success() || !o.stderr.is_empty() {
        return vec![format!("── {what} must have no warnings (#642) ──\n{}", String::from_utf8_lossy(&o.stderr))];
    }
    Vec::new()
}

/// A run result with its stdout lines sorted.
fn sorted_stdout(out: &str) -> String {
    let (head, rest) = out.split_once("-- stderr\n").unwrap_or((out, ""));
    let mut lines: Vec<&str> = head.strip_prefix("-- stdout\n").unwrap_or(head).lines().collect();
    lines.sort_unstable();
    let mut s = String::from("-- stdout (sorted)\n");
    for l in lines {
        s += l;
        s += "\n";
    }
    s + "-- stderr\n" + rest
}

fn run(path: &Path, mode: &str) -> String {
    let text = fs::read_to_string(path).unwrap();
    let name = path.file_name().unwrap().to_string_lossy().to_string();
    // Imported modules are found beside the test, and shown by their relative path.
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let dir = path.parent().unwrap().strip_prefix(root).unwrap_or(Path::new("")).to_path_buf();
    checkers::elab::collect_unmarked();
    let c = if mode == "types" || mode == "stage" {
        checkers::check_in(&name, &text, &dir)
    } else {
        checkers::parse_only(&name, &text)
    };
    // A diagnostic names a declaration only through a mark (§6 rule 8).
    let mut unmarked: Vec<String> = checkers::elab::take_unmarked().into_iter().map(|(what, message)| format!("{what} in \"{message}\"")).collect();
    if !unmarked.is_empty() {
        unmarked.dedup();
        return format!("{}\n-- checkers bug: named without a mark (`Elab::named_def`, `show_marked`):\n{}\n", c.report(), unmarked.join("\n"));
    }
    // A program without type errors loses no term to one (§7.3): the
    // prover found its sorts don't fit, so checkers has a bug.
    if c.errors() == 0 && c.ill_sorted > 0 {
        return format!("{}\n-- checkers bug: {} terms left out of proofs for a type error, with none reported\n", c.report(), c.ill_sorted);
    }
    match mode {
        "parse" => {
            let mut out = checkers::syntax::print::module(&c.module);
            if !c.diags.is_empty() {
                out += "\n";
                out += &c.report();
            }
            out
        }
        // Each function as compiled, or the errors that prevented it.
        "stage" if c.errors() == 0 => match checkers::stage(&name, &text, &dir) {
            Ok((_, shown)) => shown,
            Err(report) => report,
        },
        _ => c.report(),
    }
}

/// The repository.
const ROOT: &str = env!("CARGO_MANIFEST_DIR");

/// A case: it passes if it gives no failures. It runs on a thread with a big
/// stack, since checking recurses deeply.
fn case(name: impl Into<String>, run: impl FnOnce() -> Vec<String> + Send + 'static) -> Trial {
    Trial::test(name, move || {
        let failures = checkers::with_big_stack(move || {
            let failures = run();
            give_back();
            failures
        });
        if failures.is_empty() {
            Ok(())
        } else {
            Err(failures.join("\n").into())
        }
    })
}

// Most cases are checked in this process, one per test thread, and a check
// can hold gigabytes for a while. Memory a case frees goes back to the
// system, so the run holds about what its running cases hold, not the most
// it ever held. Rust's allocations are mimalloc's, as in `ckc`: it returns
// freed pages on its own, after a short delay. Z3's are the C library's
// `malloc`, whose freed memory stays with the process until trimmed.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

unsafe extern "C" {
    fn mi_collect(force: bool);
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    fn malloc_trim(pad: usize) -> std::ffi::c_int;
}

/// Gives the system back the memory a case freed, at its end, on its thread:
/// this thread's mimalloc heap at once, and the C library's free memory.
fn give_back() {
    // SAFETY: collects the calling thread's own mimalloc heap.
    unsafe { mi_collect(true) };
    // SAFETY: glibc's trim takes each arena's lock in turn; any thread may call it.
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    unsafe {
        malloc_trim(0);
    }
}

/// A file removed when the case using it is done.
struct Removed(PathBuf);

impl Drop for Removed {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// A directory removed, with everything in it, when what uses it is done.
struct RemovedDir(PathBuf);

impl Drop for RemovedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn main() -> std::process::ExitCode {
    let mut args = Arguments::from_args();
    // As Rust's own test harness does, `RUST_TEST_THREADS` sets the number
    // of threads when `--test-threads` doesn't.
    if args.test_threads.is_none() {
        args.test_threads = std::env::var("RUST_TEST_THREADS").ok().and_then(|n| n.parse().ok());
    }

    // Every `ckc` this run starts proves the standard library's modules once
    // between them: their verified modules, and Z3's answers to their
    // queries, are kept in a directory of this run's (inherited before any
    // is started). Each case's own modules are proved from scratch, as
    // `CHECKERS_NO_CACHE` says; the standard library's own case, in this
    // process, proves it from scratch.
    let run_dir = RemovedDir(run_dir().to_path_buf());
    std::env::set_var("CHECKERS_STD_CACHE", run_dir.0.join("std"));
    // The temporary files of what the cases run go there too: a test ended
    // at its timeout leaves its directory.
    let tmp = run_dir.0.join("tmp");
    fs::create_dir(&tmp).unwrap();
    std::env::set_var("TMPDIR", &tmp);
    // Cranelift checks the code `ckc` gives it in every case (its IR
    // verifier, off in users' builds).
    std::env::set_var("CHECKERS_VERIFY_NATIVE", "1");
    // Every `ckc` checks its file from the state of its loaded imports
    // written and read back, as a later build that reuses it would
    // (`CHECKERS_ELAB_ROUNDTRIP`, for the tests only): so each case's
    // output is also what a check reusing that state gives.
    std::env::set_var("CHECKERS_ELAB_ROUNDTRIP", "1");

    let conclusion = libtest_mimic::run(&args, cases());
    drop(run_dir);
    if conclusion.has_failed() && std::env::var_os("UPDATE_GOLDEN").is_none() {
        println!("UPDATE_GOLDEN=1 to accept the output the failing cases give");
    }
    conclusion.exit_code()
}

/// The cases, in the order the threads take them.
#[derive(Default)]
struct Cases(Vec<Trial>);

impl Cases {
    fn push(&mut self, name: impl Into<String>, run: impl FnOnce() -> Vec<String> + Send + 'static) {
        self.0.push(case(name, run));
    }

    /// A case that runs `checkers`: it fails if `checkers` doesn't build.
    fn push_tool(&mut self, name: impl Into<String>, run: impl FnOnce(&Path) -> Vec<String> + Send + 'static) {
        self.push(name, move || match tool() {
            Ok(exe) => run(exe),
            Err(_) => vec!["── `checkers` did not build (compiled/tools/checkers says why) ──".into()],
        });
    }
}

/// Every case, the longest first: the threads take them in this order. The
/// build of `checkers` comes first; the cases that run it wait for it, so
/// they come after the type checker's cases, by when it is built: the
/// longest of them (the site's, a minute) first, with the run cases and
/// others still to run beside them.
fn cases() -> Vec<Trial> {
    let root: &'static Path = Path::new(ROOT);
    let update = std::env::var_os("UPDATE_GOLDEN").is_some();
    let name = |p: &Path| p.strip_prefix(root.join("tests")).unwrap_or(p).with_extension("").display().to_string();
    let mut cases = Cases::default();

    // The build tool (M11, #586): it builds with every operation on values
    // known when compiling computed then (§8.9).
    cases.push("compiled/tools/checkers", || tool().err().map(String::from).into_iter().collect());

    // Stress tests: every run on many threads must give the same result.
    let runs: usize = std::env::var("CHECKERS_STRESS_RUNS").ok().and_then(|n| n.parse().ok()).unwrap_or(10).max(1);
    for path in files_with(&root.join("tests").join("stress"), "args") {
        cases.push(name(&path), move || {
            let mut failures = Vec::new();
            // Built once: the scheduler is stressed without checking and
            // compiling the same source on every repetition.
            let built = build_case(&path);
            let mut seen: Vec<String> = Vec::new();
            for _ in 0..runs {
                let actual = sorted_stdout(&run_case(&path, 8, &built));
                if !seen.contains(&actual) {
                    seen.push(actual);
                }
            }
            if seen.len() > 1 {
                let name = path.strip_prefix(root).unwrap().display();
                failures.push(format!("── {name}: {} different results in {runs} runs ──\n{}", seen.len(), seen.join("--- or\n")));
            } else {
                compare_as(root, &path, &path.with_extension("out"), &seen[0], update, &mut failures);
            }
            failures
        });
    }

    // The standard library's own lemmas and postconditions are proven too.
    cases.push("stdlib", || {
        let stdlib = checkers::check_stdlib();
        if stdlib.is_empty() { vec![] } else { vec![format!("── the standard library must verify ──\n{stdlib}")] }
    });

    cases.push("tools/checkers", move || {
        let tools = root.join("tools");
        let c = checkers::check_in("checkers.ck", &fs::read_to_string(tools.join("checkers.ck")).unwrap(), &tools);
        let mut failures = if c.diags.is_empty() { vec![] } else { vec![format!("── tools/checkers.ck must be clean ──\n{}", c.report())] };
        if c.errors() == 0 && c.ill_sorted > 0 {
            failures.push(format!("── tools/checkers.ck: {} terms left out of proofs for a type error, with none reported (a checkers bug) ──", c.ill_sorted));
        }
        failures
    });

    for mode in ["parse", "check", "types", "stage"] {
        for path in ck_files(&root.join("tests").join(mode)) {
            cases.push(name(&path), move || {
                let mut failures = Vec::new();
                compare_as(root, &path, &path.with_extension("out"), &run(&path, mode), update, &mut failures);
                failures
            });
        }
        if mode == "types" {
            // The site, the README and the standard library's documentation: their
            // links resolve and their code compiles (and runs) with no warnings (#642 e).
            for (i, (case_name, what)) in [("literate/site", "site/"), ("literate/README", "README.md"), ("literate/stdlib", "the standard library's documentation")].into_iter().enumerate() {
                cases.push_tool(case_name, move |exe| literate_clean(exe, i, what));
            }

            // `checkers fmt -` and `checkers` commands give their golden output.
            for path in ck_files(&root.join("tests").join("fmt")) {
                cases.push_tool(name(&path), move |exe| {
                    let mut failures = Vec::new();
                    let actual = shown(&fmt(exe, &fs::read(&path).unwrap(), root));
                    compare(root, &path.with_extension("out"), &actual, update, &mut failures);
                    failures
                });
            }
            for path in files_with(&root.join("tests").join("tool"), "args") {
                cases.push_tool(name(&path), move |exe| {
                    let mut failures = Vec::new();
                    compare(root, &path.with_extension("out"), &tool_case(exe, root, &path), update, &mut failures);
                    failures
                });
            }

            // A tool case starts without what earlier commands left beside its files.
            cases.push_tool("clean/tool", clean_tool_case);

            // Documentation (§15.6): a package's `ckc doc` lines and the pages
            // `checkers doc` writes; a site's pages and llms.txt.
            let doc_dir = root.join("tests").join("doc");
            let mut docs: Vec<PathBuf> = fs::read_dir(&doc_dir).map(|rd| rd.map(|e| e.unwrap().path()).filter(|p| p.is_dir()).collect()).unwrap_or_default();
            docs.sort();
            for dir in docs {
                let doc_dir = doc_dir.clone();
                cases.push_tool(name(&dir), move |exe| doc_case(exe, root, &doc_dir, &dir, update));
            }

            for path in files_with(&root.join("tests").join("lsp"), "session") {
                cases.push_tool(name(&path), move |exe| {
                    let mut failures = Vec::new();
                    let actual = lsp_session(exe, &path);
                    compare(root, &path.with_extension("out"), &actual, update, &mut failures);
                    failures
                });
            }

            // The repository: formatted where it should be; everywhere, formatting
            // is a fixed point that keeps the syntax tree.
            let mut all = Vec::new();
            for d in ["tools", "examples", "bench", "stdlib", "smt", "tests"] {
                ck_tree(&root.join(d), &mut all);
            }
            for path in all {
                let rel = path.strip_prefix(root).unwrap().display().to_string();
                cases.push_tool(format!("formatted/{rel}"), move |exe| formatted(exe, root, &path));
            }
        }
    }

    // `ckc complete` (§15.5, #626): each `‸` in the file is a cursor.
    for path in ck_files(&root.join("tests").join("complete")) {
        cases.push(name(&path), move || {
            let mut failures = Vec::new();
            let rel = path.strip_prefix(root).unwrap().to_string_lossy().to_string();
            let marked = fs::read_to_string(&path).unwrap();
            let text = marked.replace('‸', "");
            let mut actual = String::new();
            let mut removed = 0;
            for (at, _) in marked.match_indices('‸') {
                let at = at - removed;
                removed += '‸'.len_utf8();
                let line = text[..at].matches('\n').count();
                let col = at - text[..at].rfind('\n').map_or(0, |i| i + 1);
                let overlay = format!("{{{}:{}}}", json_str(&rel), json_str(&text));
                let mut child = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"))
                    .env("CHECKERS_NO_CACHE", "1")
                    .env("CHECKERS_NAME_CHECK", "1")
                    .current_dir(root)
                    .args(["complete", "--overlay", "-", &rel, &line.to_string(), &col.to_string()])
                    .stdin(std::process::Stdio::piped())
                    .stdout(std::process::Stdio::piped())
                    .stderr(std::process::Stdio::piped())
                    .spawn()
                    .expect("run ckc complete");
                child.stdin.take().unwrap().write_all(overlay.as_bytes()).unwrap();
                let out = child.wait_with_output().unwrap();
                actual += &format!("== line {}, column {}\n", line + 1, col + 1);
                for l in String::from_utf8_lossy(&out.stdout).lines() {
                    actual += &complete_line(l);
                }
                actual += &String::from_utf8_lossy(&out.stderr);
            }
            compare(root, &path.with_extension("out"), &actual, update, &mut failures);
            failures
        });
    }

    // `ckc check --json` (§15.5).
    for path in ck_files(&root.join("tests").join("json")) {
        cases.push(name(&path), move || {
            let mut failures = Vec::new();
            let rel = path.strip_prefix(root).unwrap().to_string_lossy().to_string();
            let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"));
            cmd.env("CHECKERS_NO_CACHE", "1").env("CHECKERS_NAME_CHECK", "1").current_dir(root).arg("check").arg("--json");
            let overlay = path.with_extension("overlay");
            if overlay.exists() {
                cmd.arg("--overlay").arg(&overlay);
            }
            let out = cmd.arg(&rel).output().expect("run ckc check --json");
            let root_text = root.canonicalize().unwrap().to_string_lossy().to_string();
            let actual = format!("{}-- exit {}\n", String::from_utf8_lossy(&out.stdout), out.status.code().unwrap_or(-1))
                .replace(&root_text, "$ROOT")
                + &String::from_utf8_lossy(&out.stderr);
            compare_as(root, &path, &path.with_extension("out"), &actual, update, &mut failures);
            failures
        });
    }

    let run_dir = root.join("tests").join("run");
    for path in files_with(&run_dir, "args") {
        cases.push(name(&path), move || {
            let mut failures = Vec::new();
            compare_as(root, &path, &path.with_extension("out"), &run_case(&path, 1, &build_case(&path)), update, &mut failures);
            failures
        });
    }

    // `CHECKERS_SMT_CORPUS` (§7.2): the report, then the queries written for
    // the program's own module and Z3's answers, in name order.
    for path in ck_files(&root.join("tests").join("corpus")) {
        cases.push(name(&path), move || {
            let mut failures = Vec::new();
            let rel = path.strip_prefix(root).unwrap().to_string_lossy().to_string();
            let module = path.file_stem().unwrap().to_string_lossy().to_string();
            let dir = std::env::temp_dir().join(format!("checkers-golden-{}-corpus-{module}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"))
                .env("CHECKERS_SMT_CORPUS", &dir)
                .current_dir(root)
                .args(["check", "--no-cache", &rel])
                .output()
                .expect("run ckc check");
            let mut actual = format!("{}{}-- exit {}\n", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr), out.status.code().unwrap_or(-1));
            let mut names: Vec<String> = fs::read_dir(&dir).map(|rd| rd.map(|e| e.unwrap().file_name().to_string_lossy().to_string()).collect()).unwrap_or_default();
            names.sort();
            actual += &format!("-- written: {}\n", names.join(", "));
            let own = dir.join(&module);
            for f in if own.is_dir() { files_with(&own, "smt2") } else { Vec::new() } {
                for g in [f.clone(), f.with_extension("z3")] {
                    actual += &format!("== {module}/{}\n{}", g.file_name().unwrap().to_string_lossy(), fs::read_to_string(&g).unwrap_or_else(|_| "(missing)\n".into()));
                }
            }
            let _ = fs::remove_dir_all(&dir);
            compare_as(root, &path, &path.with_extension("out"), &actual, update, &mut failures);
            failures
        });
    }

    // Every program in tests/run/ and tests/stress/ is run by a case: a
    // `.ck` file no `.args` names on its first line would never be run.
    for dir in ["run", "stress"] {
        cases.push(format!("programs/{dir}"), move || {
            let dir = root.join("tests").join(dir);
            let run: Vec<PathBuf> = files_with(&dir, "args")
                .iter()
                .filter_map(|args| fs::read_to_string(args).unwrap().lines().next().and_then(|p| dir.join(p).canonicalize().ok()))
                .collect();
            ck_files(&dir)
                .into_iter()
                .filter(|ck| !run.contains(&ck.canonicalize().unwrap()))
                .map(|ck| format!("── {}: no `.args` runs it (a module the cases import goes in a subdirectory) ──", ck.strip_prefix(root).unwrap().display()))
                .collect()
        });
    }

    // Every standard-library file, checked by itself, is clean, as any file
    // checked by itself is warned about (its unused code too, §9.7).
    for m in checkers::elab::stdlib::modules() {
        let rel = m.strip_prefix("std.").unwrap().replace('.', "/");
        cases.push(format!("stdlib/{rel}"), move || {
            let file = format!("stdlib/{rel}.ck");
            let path = root.join(&file);
            let text = fs::read_to_string(&path).unwrap();
            let c = checkers::check_in(&file, &text, path.parent().unwrap());
            if c.diags.is_empty() { vec![] } else { vec![format!("── {file} must be clean ──\n{}", c.report())] }
        });
    }

    for dir in ["examples", "bench"] {
        for path in ck_files(&root.join(dir)) {
            let file = path.file_name().unwrap().to_string_lossy().to_string();
            cases.push(format!("{dir}/{}", path.file_stem().unwrap().to_string_lossy()), move || {
                let text = fs::read_to_string(&path).unwrap();
                let c = checkers::check_in(&file, &text, &root.join(dir));
                let mut failures = if c.diags.is_empty() { vec![] } else { vec![format!("── {dir}/{file} must be clean ──\n{}", c.report())] };
                // No term is left out of its proofs for a type error (§7.3).
                if c.errors() == 0 && c.ill_sorted > 0 {
                    failures.push(format!("── {dir}/{file}: {} terms left out of proofs for a type error, with none reported (a checkers bug) ──", c.ill_sorted));
                }
                failures
            });
        }
    }

    smt_package(&mut cases, root, update);

    // Every example and benchmark with a `main` compiled with the check on
    // (§8.9): every operation on values known when compiling is computed then.
    for dir in ["examples", "bench"] {
        for path in ck_files(&root.join(dir)) {
            if !fs::read_to_string(&path).unwrap().lines().any(|l| l.starts_with("export ") && l.contains("fn main ")) {
                continue;
            }
            let stem = path.file_stem().unwrap().to_string_lossy().to_string();
            cases.push(format!("compiled/{dir}/{stem}"), move || {
                let exe = own_dir(&format!("compiled-{dir}-{stem}"));
                let built = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"))
                    .env("CHECKERS_NO_CACHE", "1")
                    .env("CHECKERS_NAME_CHECK", "1")
                    .env("CHECKERS_RESIDUAL_CHECK", "1")
                    .arg("build")
                    .arg(&path)
                    .arg("-o")
                    .arg(exe.0.join(&stem))
                    .current_dir(root)
                    .output()
                    .expect("run ckc build");
                if built.status.success() { vec![] } else { vec![format!("── build {} ──\n{}", path.display(), String::from_utf8_lossy(&built.stderr))] }
            });
        }
    }

    cases.0
}

/// The solver package (#72): its modules check clean; its command builds;
/// `main parse` gives each `tests/smt/*.smt2` case's output; `main` answers
/// each `tests/smt/answer/*.smt2`; `main why` each `tests/smt/why/*.smt2`;
/// `main clauses` each `tests/smt/clauses/*.smt2`;
/// `main compare` gives `tests/smt/compare/compare.out`;
/// `main reserved` lists `smt/reserved.txt`.
fn smt_package(cases: &mut Cases, root: &'static Path, update: bool) {
    let pkg = root.join("smt");
    for path in ck_files(&pkg) {
        let pkg = pkg.clone();
        let name = path.strip_prefix(root).unwrap().with_extension("").display().to_string();
        cases.push(name.clone(), move || {
            let file = path.file_name().unwrap().to_string_lossy().to_string();
            let c = checkers::check_in(&file, &fs::read_to_string(&path).unwrap(), &pkg);
            if c.diags.is_empty() { vec![] } else { vec![format!("── {name}.ck must be clean ──\n{}", c.report())] }
        });
    }
    cases.push("compiled/smt/main", move || {
        let mut failures = Vec::new();
        let exe = Removed(std::env::temp_dir().join(format!("checkers-golden-{}-smt", std::process::id())));
        let built = std::process::Command::new(env!("CARGO_BIN_EXE_ckc"))
            .env("CHECKERS_NO_CACHE", "1")
            .args(["build", "smt/main.ck", "-o"])
            .arg(&exe.0)
            .current_dir(root)
            .output()
            .expect("run ckc build");
        if !built.status.success() {
            return vec![format!("── build smt/main.ck ──\n{}", String::from_utf8_lossy(&built.stderr))];
        }
        for path in files_with(&root.join("tests").join("smt"), "smt2") {
            let actual = shown(&run_with(&exe.0, &["parse"], &fs::read(&path).unwrap(), root));
            compare(root, &path.with_extension("out"), &actual, update, &mut failures);
        }
        for path in files_with(&root.join("tests").join("smt").join("model"), "smt2") {
            let query = path.strip_prefix(root).unwrap().display().to_string();
            let answer = path.with_extension("z3").strip_prefix(root).unwrap().display().to_string();
            let unmarked = path.file_name().unwrap().to_string_lossy().starts_with("unmarked_");
            let args: Vec<&str> = if unmarked { vec!["model", &query, &answer] } else { vec!["model", "--terminating", &query, &answer] };
            let actual = shown(&run_with(&exe.0, &args, b"", root));
            compare(root, &path.with_extension("out"), &actual, update, &mut failures);
        }
        datatype_scaling(&exe.0, root, &mut failures);
        // `main` answers each `tests/smt/answer/*.smt2` as `z3 -in` would.
        for path in files_with(&root.join("tests").join("smt").join("answer"), "smt2") {
            let actual = shown(&run_with(&exe.0, &[], &fs::read(&path).unwrap(), root));
            compare(root, &path.with_extension("out"), &actual, update, &mut failures);
        }
        // `main why` gives each `tests/smt/why/*.smt2`'s answer with the
        // size of its refutation or the reason it gave up.
        for path in files_with(&root.join("tests").join("smt").join("why"), "smt2") {
            let actual = shown(&run_with(&exe.0, &["why"], &fs::read(&path).unwrap(), root));
            compare(root, &path.with_extension("out"), &actual, update, &mut failures);
        }
        // `main clauses` gives each `tests/smt/clauses/*.smt2`'s clauses as DIMACS.
        for path in files_with(&root.join("tests").join("smt").join("clauses"), "smt2") {
            let actual = shown(&run_with(&exe.0, &["clauses"], &fs::read(&path).unwrap(), root));
            compare(root, &path.with_extension("out"), &actual, update, &mut failures);
        }
        // `main compare` on a small corpus, with a stand-in for `z3`.
        let changed = Removed(std::env::temp_dir().join(format!("checkers-golden-{}-changed", std::process::id())));
        let saved = Removed(std::env::temp_dir().join(format!("checkers-golden-{}-saved", std::process::id())));
        let dir = "tests/smt/compare";
        let out = run_with(
            &exe.0,
            &[
                "compare",
                "--z3",
                &format!("{dir}/fake-z3"),
                "--baseline",
                &format!("{dir}/baseline"),
                "--changed",
                &changed.0.to_string_lossy(),
                "--save",
                &saved.0.to_string_lossy(),
                &format!("{dir}/corpus"),
            ],
            b"",
            root,
        );
        let actual = format!(
            "{}-- changed\n{}-- saved\n{}",
            our_time_masked(&shown(&out)),
            fs::read_to_string(&changed.0).unwrap_or_default(),
            fs::read_to_string(&saved.0).unwrap_or_default()
        );
        compare(root, &root.join(dir).join("compare.out"), &actual, update, &mut failures);
        // `main models` accounts for every file of a directory.
        let out = run_with(&exe.0, &["models", "--terminating", "tests/smt/models/corpus"], b"", root);
        compare(root, &root.join("tests/smt/models/models.out"), &shown(&out), update, &mut failures);
        // `--z3` with a stand-in for `z3` that now answers `unsat`, a
        // program that can't be run, and no directory: each fails the run.
        let z3 = "tests/smt/compare/fake-z3";
        let asked = run_with(&exe.0, &["models", "--terminating", "--z3", z3, "tests/smt/models/z3"], b"", root);
        let unrun = run_with(&exe.0, &["models", "--z3", "tests/smt/models/no-such-program", "tests/smt/models/z3"], b"", root);
        let none = run_with(&exe.0, &["models"], b"", root);
        let actual = format!("-- asked again\n{}-- can't run\n{}-- no directory\n{}", shown(&asked), shown(&unrun), shown(&none));
        compare(root, &root.join("tests/smt/models/z3.out"), &actual, update, &mut failures);
        // An argument that isn't UTF-8 is an error, named in the message.
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            let bad = run_with_os(&exe.0, &[std::ffi::OsStr::from_bytes(b"pa\xffrse")], b"", root, &[]);
            compare(root, &root.join("tests/smt/args/not_utf8.out"), &shown(&bad), update, &mut failures);
        }
        // The reader's reserved spellings are those scripts/reserved.py
        // measured with Z3 (smt/reserved.txt); never rewritten here.
        let listed = run_with(&exe.0, &["reserved"], b"", root);
        let measured = fs::read_to_string(root.join("smt").join("reserved.txt")).unwrap_or_default();
        if !listed.status.success() || String::from_utf8_lossy(&listed.stdout) != measured {
            failures.push(format!(
                "── main reserved ──\nthe reader's reserved spellings differ from smt/reserved.txt; run scripts/reserved.py\n{}",
                shown(&listed)
            ));
        }
        failures
    });
}

/// The datatype check's time grows with the query: `main parse`'s time on
/// a query and on one four times its size. Within one declaration (its
/// parameters, a datatype nested in itself, a parameter passed round),
/// four times the size may take at most ten times as long, which no search
/// over choices of parameters can (each was exponential once). Over many
/// declarations, each looks at the datatypes before it (places over every
/// datatype of the signature), as reading the query does, so four times
/// the declarations may take at most twenty times as long: quadratic work
/// takes sixteen, cubic sixty-four.
fn datatype_scaling(exe: &Path, root: &Path, failures: &mut Vec<String>) {
    fn query(decls: String) -> Vec<u8> {
        format!("(set-logic ALL)\n{decls}(assert (not false))\n(check-sat)\n").into_bytes()
    }
    fn params(n: usize) -> String {
        let ps: Vec<String> = (1..=n).map(|i| format!("A{i}")).collect();
        let fs: Vec<String> = (1..=n).map(|i| format!("(f{i} A{i})")).collect();
        format!("(declare-datatypes ((R {n})) ((par ({}) ((r {})))))\n", ps.join(" "), fs.join(" "))
    }
    fn rotated(n: usize) -> String {
        let ps: Vec<String> = (0..=n).map(|i| format!("A{i}")).collect();
        let rs: Vec<String> = (1..=n).chain([0]).map(|i| format!("A{i}")).collect();
        format!("(declare-datatypes ((M {})) ((par ({}) ((base (b A0)) (m (x (M {})))))))\n", n + 1, ps.join(" "), rs.join(" "))
    }
    fn nested(n: usize) -> String {
        let t = (0..n).fold("Int".to_string(), |t, _| format!("(P {t} T)"));
        format!(
            "(declare-datatypes ((Opt 1)) ((par (B) ((none) (some (v B))))))\n\
             (declare-datatypes ((P 2)) ((par (A B) ((p (x A) (y A) (z (Opt B)))))))\n\
             (declare-datatypes ((T 0)) (((leaf) (mk (q {t})))))\n"
        )
    }
    fn chained(n: usize) -> String {
        let mut s = "(declare-datatypes ((B0 1)) ((par (A) ((b0 (v0 A))))))\n".to_string();
        for i in 1..n {
            s += &format!("(declare-datatypes ((B{i} 1)) ((par (A) ((b{i} (v{i} (B{} A)))))))\n", i - 1);
        }
        s
    }
    fn group(n: usize) -> String {
        let heads: Vec<String> = (1..=n).map(|i| format!("(G{i} 0)")).collect();
        let mut bodies: Vec<String> = (1..n).map(|i| format!("((g{i} (h{i} G{})))", i + 1)).collect();
        bodies.push(format!("((g{n} (h{n} G1)) (gb))"));
        format!("(declare-datatypes ({}) ({}))\n", heads.join(" "), bodies.join(" "))
    }
    // The fastest of three runs, in milliseconds: the least disturbed.
    let time = |name: &str, src: &[u8], failures: &mut Vec<String>| -> f64 {
        (0..3)
            .map(|_| {
                let start = std::time::Instant::now();
                let out = run_with(exe, &["parse"], src, root);
                let ms = start.elapsed().as_secs_f64() * 1000.0;
                if !out.status.success() {
                    failures.push(format!("── datatype scaling: {name} ──\n{}", String::from_utf8_lossy(&out.stdout)));
                }
                ms
            })
            .fold(f64::INFINITY, f64::min)
    };
    // A name, the query of size `n`, the smaller `n`, and how many times as
    // long the larger may take.
    type Case = (&'static str, fn(usize) -> String, usize, f64);
    let cases: [Case; 5] = [
        ("parameters", params, 16, 10.0),
        ("rotated parameters", rotated, 16, 10.0),
        ("nested in itself", nested, 16, 10.0),
        ("declarations", chained, 100, 20.0),
        ("one group", group, 100, 20.0),
    ];
    for (name, make, n, most) in cases {
        let small = time(name, &query(make(n)), failures);
        let large = time(name, &query(make(4 * n)), failures);
        if large >= most * small.max(20.0) {
            failures.push(format!("── datatype scaling: {name} ──\n{n} took {small:.0} ms, {} took {large:.0} ms", 4 * n));
        }
    }
}

/// `text` with the time `main compare` measured for our answers, which
/// differs from run to run, shown as `TIME`: `Time: ours TIME (…`. Only a
/// duration as `std.time` shows one (digits, a `.`, a unit) is masked, so
/// a missing or malformed line still fails the test.
fn our_time_masked(text: &str) -> String {
    let key = "Time: ours ";
    let Some(at) = text.find(key) else { return text.to_string() };
    let start = at + key.len();
    let Some(len) = text[start..].find(" (") else { return text.to_string() };
    let shown = &text[start..start + len];
    let number = shown.trim_end_matches(|c: char| c.is_ascii_alphabetic() || c == 'µ');
    let unit = &shown[number.len()..];
    let is_duration = !number.is_empty()
        && number.chars().all(|c| c.is_ascii_digit() || c == '.')
        && ["ns", "µs", "ms", "s", "m", "h"].contains(&unit);
    if is_duration {
        format!("{}TIME{}", &text[..start], &text[start + len..])
    } else {
        text.to_string()
    }
}

/// Run a `tests/lsp/NAME.session` against `checkers lsp` (§15.5).
fn lsp_session(exe: &Path, path: &Path) -> String {
    use std::io::{BufRead, BufReader, Read};
    use std::sync::mpsc;
    let copy = copy_of(&format!("lsp-{}", path.file_stem().unwrap().to_string_lossy()), &["tests/lsp", "stdlib"]);
    let dir = copy.0.join("tests/lsp");
    // What the messages show as `$ROOT`: the repository the server sees.
    let root_text = copy.0.to_str().unwrap().to_string();
    let mut child = std::process::Command::new(exe)
        .arg("lsp")
        .env("CKC", env!("CARGO_BIN_EXE_ckc"))
        .env("CHECKERS_NO_CACHE", "1")
        .env("CHECKERS_NAME_CHECK", "1")
        .env("CHECKERS_THREADS", "1")
        .env("CHECKERS_STD", copy.0.join("stdlib"))
        .current_dir(&dir)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("run checkers lsp");
    let mut stdin = child.stdin.take().unwrap();
    let stdout = child.stdout.take().unwrap();
    let (tx, rx) = mpsc::channel::<String>();
    std::thread::spawn(move || {
        let mut r = BufReader::new(stdout);
        loop {
            let mut n = None;
            loop {
                let mut line = String::new();
                if r.read_line(&mut line).unwrap_or(0) == 0 {
                    return;
                }
                let line = line.trim_end();
                if line.is_empty() {
                    break;
                }
                if let Some(v) = line.strip_prefix("Content-Length:") {
                    n = v.trim().parse::<usize>().ok();
                }
            }
            let mut body = vec![0; n.unwrap_or(0)];
            if r.read_exact(&mut body).is_err() {
                return;
            }
            let _ = tx.send(String::from_utf8_lossy(&body).to_string());
        }
    });
    let mut out = String::new();
    let text_of = |name: &str| -> String {
        let t = fs::read_to_string(dir.join(name)).unwrap_or_default();
        checkers::json::string(&t)
    };
    for line in fs::read_to_string(path).unwrap().lines() {
        if let Some(msg) = line.strip_prefix("> ") {
            let mut m = msg.replace("$ROOT", &root_text);
            while let Some(k) = m.find("$TEXT(") {
                let end = k + m[k..].find(')').unwrap();
                let name = m[k + 6..end].to_string();
                m.replace_range(k..=end, &text_of(&name));
            }
            let framed = format!("Content-Length: {}\r\n\r\n{m}", m.len());
            if stdin.write_all(framed.as_bytes()).is_err() {
                out += "-- the server closed its input\n";
                break;
            }
            let _ = stdin.flush();
        } else if let Some(n) = line.strip_prefix("< ") {
            for _ in 0..n.trim().parse::<usize>().unwrap_or(0) {
                match rx.recv_timeout(std::time::Duration::from_secs(60)) {
                    Ok(m) => out += &format!("{}\n", m.replace(&root_text, "$ROOT")),
                    Err(_) => {
                        out += "-- timed out waiting for a message\n";
                        break;
                    }
                }
            }
        }
    }
    drop(stdin);
    let status = child.wait().expect("wait for checkers lsp");
    while let Ok(m) = rx.recv_timeout(std::time::Duration::from_millis(200)) {
        out += &format!("{}\n", m.replace(&root_text, "$ROOT"));
    }
    let mut err = String::new();
    if let Some(mut e) = child.stderr.take() {
        let _ = e.read_to_string(&mut err);
    }
    out + &format!("-- exit {}\n{err}", status.code().unwrap_or(-1))
}
