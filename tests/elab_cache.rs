//! A build elaborates only what changed (#1401): the elaborator's state once
//! a program's imports are loaded is kept in `.checkers/elab/`, after each
//! of its imports, and a later check reuses the last one whose texts are
//! all unchanged, so it elaborates the modules loaded from the first
//! change on, and the program's own module, and nothing else. Work is
//! counted, not timed: `CHECKERS_CACHE_STATS=1` says how many modules were
//! elaborated. A check that reuses gives exactly what one that doesn't
//! gives.

use std::path::{Path, PathBuf};
use std::process::Command;

/// `ckc ARGS` in `dir`, with `env`: its output (diagnostics and summary,
/// both streams, without the cache's lines), and the number of modules it
/// elaborated.
fn ckc(dir: &Path, args: &[&str], env: &[(&str, &Path)]) -> (String, usize) {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_ckc"));
    // The standard library's proofs are shared by the tests (not its
    // elaboration, which is the program's).
    let std_cache = std::env::temp_dir().join(format!("checkers-elab-cache-std-{}", std::process::id()));
    cmd.args(args).env("CHECKERS_CACHE_STATS", "1").env("CHECKERS_STD_CACHE", std_cache).env_remove("CHECKERS_NO_CACHE").current_dir(dir);
    for (k, v) in env {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("run ckc");
    let all = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let line = all.lines().find(|l| l.contains(" modules elaborated;")).unwrap_or_else(|| panic!("a cache line:\n{all}"));
    let n = line.trim_start_matches("cache: ").split_whitespace().next().unwrap().parse().unwrap();
    let shown = all.lines().filter(|l| !l.starts_with("cache: ")).map(|l| format!("{l}\n")).collect();
    (shown, n)
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checkers-elab-cache-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

const MAIN: &str = "module main

import std.json
import first
import second

export fn both x -> r : x~Int, r~Int
    first.inc (second.inc x)
";

const FIRST: &str = "module first

export fn inc x -> r : x~Int, r~Int, r == x + 1
    x + 1
";

const SECOND: &str = "module second

export fn inc x -> r : x~Int, r~Int, r == x + 1
    x + 1
";

fn program(name: &str) -> PathBuf {
    let dir = scratch(name);
    std::fs::write(dir.join("main.ck"), MAIN).unwrap();
    std::fs::write(dir.join("first.ck"), FIRST).unwrap();
    std::fs::write(dir.join("second.ck"), SECOND).unwrap();
    dir
}

fn edit(path: &Path, from: &str, to: &str) {
    let text = std::fs::read_to_string(path).unwrap();
    assert!(text.contains(from), "{from:?} in {}", path.display());
    std::fs::write(path, text.replacen(from, to, 1)).unwrap();
}

/// The same check from scratch, nothing reused or kept: what a check that
/// reuses must give.
fn fresh(dir: &Path, env: &[(&str, &Path)]) -> String {
    let (out, _) = ckc(dir, &["--no-cache", "check", "main.ck"], env);
    out
}

#[test]
fn only_what_changed_is_elaborated() {
    let dir = program("changes");
    let check = || ckc(&dir, &["check", "main.ck"], &[]);
    let (out, all) = check();
    assert!(out.contains("0 errors"), "{out}");
    assert_eq!(out, fresh(&dir, &[]));
    // Nothing changed: the program's own module only.
    let (again, n) = check();
    assert_eq!((again, n), (out.clone(), 1));
    // The program's module changed: still only it.
    edit(&dir.join("main.ck"), "export fn both", "fn unused y -> r : y~Int, r~Int\n    y\n\nexport fn both");
    let (out, n) = check();
    assert_eq!(n, 1);
    assert_eq!(out, fresh(&dir, &[]));
    assert!(out.contains("W02"), "the unused function's warning:\n{out}");
    // Its second import changed: that module and the program's.
    edit(&dir.join("second.ck"), "    x + 1", "    1 + x");
    let (out, n) = check();
    assert_eq!(n, 2);
    assert_eq!(out, fresh(&dir, &[]));
    // Its first program module changed: that module, the second, and the
    // program's (`std.json`, imported before, isn't).
    edit(&dir.join("first.ck"), "    x + 1", "    1 + x");
    let (out, n) = check();
    assert_eq!(n, 3);
    assert_eq!(out, fresh(&dir, &[]));
    assert!(all > 3, "the standard library's modules too: {all}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_error_in_an_import_is_never_reused_away() {
    let dir = program("error");
    let check = || ckc(&dir, &["check", "main.ck"], &[]);
    check();
    edit(&dir.join("second.ck"), "r == x + 1", "r == x + 2");
    let (out, _) = check();
    assert!(out.contains("1 error"), "the broken postcondition:\n{out}");
    assert_eq!(out, fresh(&dir, &[]));
    // Again: what had the error isn't kept, so it is reported again.
    let (again, _) = check();
    assert_eq!(again, out);
    // A type error, in the module the program imports first.
    edit(&dir.join("first.ck"), "    x + 1", "    \"one\"");
    let (out, _) = check();
    assert!(out.contains("first.ck"), "{out}");
    assert_eq!(out, fresh(&dir, &[]));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_change_to_the_standard_library_is_seen() {
    let dir = program("std");
    let std = dir.join("std");
    copy_dir(&Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib"), &std);
    let env: &[(&str, &Path)] = &[("CHECKERS_STD", &std)];
    let check = || ckc(&dir, &["check", "main.ck"], env);
    let (_, all) = check();
    assert_eq!(check().1, 1);
    // A module no program here imports: every module is elaborated again
    // (one module may read another's source).
    let json = std.join("json.ck");
    let text = std::fs::read_to_string(&json).unwrap();
    std::fs::write(&json, format!("{text}\nfn added x -> r : x~Int, r~Int\n    x\n")).unwrap();
    let (out, n) = check();
    assert_eq!(n, all);
    assert_eq!(out, fresh(&dir, env));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_cache_keeps_nothing() {
    let dir = program("off");
    let (_, all) = ckc(&dir, &["--no-cache", "check", "main.ck"], &[]);
    let (_, n) = ckc(&dir, &["--no-cache", "check", "main.ck"], &[]);
    assert_eq!(n, all);
    assert!(!dir.join(".checkers/elab").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_import_cycle_is_reported_as_before() {
    let dir = program("cycle");
    edit(&dir.join("second.ck"), "module second\n", "module second\n\nimport main\n");
    let (out, _) = ckc(&dir, &["check", "main.ck"], &[]);
    assert!(out.contains("import cycle"), "{out}");
    assert_eq!(out, fresh(&dir, &[]));
    assert_eq!(ckc(&dir, &["check", "main.ck"], &[]).0, out);
    let _ = std::fs::remove_dir_all(&dir);
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap().flatten() {
        let p = e.path();
        if p.is_dir() {
            copy_dir(&p, &to.join(e.file_name()));
        } else {
            std::fs::copy(&p, to.join(e.file_name())).unwrap();
        }
    }
}
