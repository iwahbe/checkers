//! Builds kept (SPEC §15.1): a `ckc build` or `ckc run` whose inputs are
//! all unchanged does no work at all (no phase runs: `CHECKERS_PHASE_TIME`
//! prints only `unchanged`), and reports what the build reported; any
//! change to what it was built from (a module's text, an unsaved file's,
//! `--release`, an environment variable that changes code generation) does
//! the build again, and an output file changed since is replaced.

use std::path::{Path, PathBuf};
use std::process::Command;

/// A directory with a program of two modules: `main.ck`, printing
/// `a.b`'s greeting and exiting with the number of its arguments.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checkers-build-cache-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("a")).unwrap();
    std::fs::write(
        dir.join("main.ck"),
        "module main

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import a.b (greeting)

fn stray n -> r : n~Int, r~Int
    n

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line greeting term
        pure (if args == [] then Success else Failure 3)
",
    )
    .unwrap();
    greet(&dir, "one");
    dir
}

fn greet(dir: &Path, word: &str) {
    std::fs::write(dir.join("a/b.ck"), format!("module a.b\n\nexport fn greeting -> s : s~String\n    \"{word}\"\n")).unwrap();
}

/// The standard library's proofs, shared by this file's tests.
fn std_cache() -> PathBuf {
    std::env::temp_dir().join(format!("checkers-build-cache-std-{}", std::process::id()))
}

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

impl Out {
    /// The phases that ran, without their times (`FILE: PHASE N ms`).
    fn phases(&self) -> Vec<String> {
        self.stderr
            .lines()
            .filter(|l| l.starts_with("main.ck: ") && l.ends_with(" ms"))
            .map(|l| l["main.ck: ".len()..].rsplit_once(' ').unwrap().0.rsplit_once(' ').unwrap().0.to_string())
            .collect()
    }
    /// Standard error without the phases' lines.
    fn report(&self) -> String {
        self.stderr.lines().filter(|l| !(l.starts_with("main.ck: ") && l.ends_with(" ms"))).map(|l| format!("{l}\n")).collect()
    }
    fn reused(&self) -> bool {
        self.phases() == ["unchanged"]
    }
}

fn ckc(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> Out {
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(args)
        .env("CHECKERS_PHASE_TIME", "1")
        .env("CHECKERS_STD_CACHE", std_cache())
        .envs(env.iter().copied())
        .current_dir(dir)
        .output()
        .expect("run ckc");
    Out { code: out.status.code().unwrap_or(-1), stdout: String::from_utf8_lossy(&out.stdout).into(), stderr: String::from_utf8_lossy(&out.stderr).into() }
}

fn program(dir: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(dir.join("prog")).args(args).output().expect("run the program");
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into())
}

#[test]
fn unchanged_build_does_no_work() {
    let dir = scratch("unchanged");
    let first = ckc(&dir, &["build", "main.ck", "-o", "prog"], &[]);
    assert_eq!(first.code, 0, "{}", first.stderr);
    assert!(first.phases().contains(&"types".to_string()), "{}", first.stderr);
    assert!(first.report().contains("warning[W020]"), "{}", first.stderr);
    assert_eq!(program(&dir, &[]), (0, "one\n".into()));

    // Nothing changed: no phase runs, and the warning is reported again.
    let again = ckc(&dir, &["build", "main.ck", "-o", "prog"], &[]);
    assert_eq!(again.code, 0, "{}", again.stderr);
    assert!(again.reused(), "{}", again.stderr);
    assert_eq!(again.report(), first.report());
    assert_eq!(program(&dir, &[]), (0, "one\n".into()));

    // `run` reuses the same program, with the program's arguments and
    // exit code.
    let run = ckc(&dir, &["run", "main.ck", "x"], &[]);
    assert!(run.reused(), "{}", run.stderr);
    assert_eq!((run.code, run.stdout.as_str()), (3, "one\n"));
    assert_eq!(run.report(), first.report());

    // An output changed since is replaced, without building again.
    std::fs::write(dir.join("prog"), "not the program").unwrap();
    let replaced = ckc(&dir, &["build", "main.ck", "-o", "prog"], &[]);
    assert!(replaced.reused(), "{}", replaced.stderr);
    assert_eq!(program(&dir, &[]), (0, "one\n".into()));
}

#[test]
fn changes_build_again() {
    let dir = scratch("changes");
    let built = |args: &[&str], env: &[(&str, &str)]| {
        let out = ckc(&dir, args, env);
        assert_eq!(out.code, 0, "{}", out.stderr);
        out
    };
    let mut build = vec!["build", "main.ck", "-o", "prog"];
    assert!(!built(&build, &[]).reused());
    assert!(built(&build, &[]).reused());

    // An imported module's text.
    greet(&dir, "two");
    assert!(!built(&build, &[]).reused());
    assert_eq!(program(&dir, &[]), (0, "two\n".into()));
    assert!(built(&build, &[]).reused());

    // An unsaved file's text, for `run`.
    std::fs::write(dir.join("overlay.json"), r#"{"a/b.ck": "module a.b\n\nexport fn greeting -> s : s~String\n    \"three\"\n"}"#).unwrap();
    let unsaved = built(&["run", "--overlay", "overlay.json", "main.ck"], &[]);
    assert!(!unsaved.reused());
    assert_eq!(unsaved.stdout, "three\n");
    let saved = built(&["run", "main.ck"], &[]);
    assert!(!saved.reused());
    assert_eq!(saved.stdout, "two\n");

    // An option, and an environment variable changing the code.
    build.insert(1, "--release");
    assert!(!built(&build, &[]).reused());
    assert!(built(&build, &[]).reused());
    assert!(!built(&build, &[("CHECKERS_NO_FOLD", "1")]).reused());
    assert!(built(&build, &[("CHECKERS_NO_FOLD", "1")]).reused());
    // One that the program reads when it runs changes nothing built.
    assert!(built(&build, &[("CHECKERS_NO_FOLD", "1"), ("CHECKERS_THREADS", "1")]).reused());
}

#[test]
fn nothing_kept_with_errors_or_without_cache() {
    let dir = scratch("errors");
    std::fs::write(dir.join("a/b.ck"), "module a.b\n\nexport fn greeting -> s : s~String\n    1\n").unwrap();
    for _ in 0..2 {
        let out = ckc(&dir, &["build", "main.ck", "-o", "prog"], &[]);
        assert_eq!(out.code, 2, "{}", out.stderr);
        assert!(out.report().contains("error["), "{}", out.stderr);
        assert!(!out.reused());
    }
    assert!(!dir.join("prog").exists());
    greet(&dir, "one");
    for _ in 0..2 {
        let out = ckc(&dir, &["build", "--no-cache", "main.ck", "-o", "prog"], &[]);
        assert_eq!(out.code, 0, "{}", out.stderr);
        assert!(!out.reused());
    }
    assert!(!dir.join(".checkers/programs").exists() || std::fs::read_dir(dir.join(".checkers/programs")).unwrap().next().is_none());
}
