//! Builds kept (SPEC §15.1): a `ckc build` whose inputs are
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

import std.system (System, ExitCode, Success, Failure)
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
    Out { code: out.status.code().unwrap_or(-1), stderr: String::from_utf8_lossy(&out.stderr).into() }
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

    // The program kept gets its arguments, and gives its exit code.
    assert_eq!(program(&dir, &["x"]), (3, "one\n".into()));

    // An output changed since is replaced, without building again. The
    // change is a new file renamed over it, as a program that has run must
    // be changed: the system may hold it a while after its process ends, and
    // until then refuses to write it in place.
    std::fs::write(dir.join("prog.new"), "not the program").unwrap();
    std::fs::rename(dir.join("prog.new"), dir.join("prog")).unwrap();
    assert_eq!(std::fs::read(dir.join("prog")).unwrap(), b"not the program");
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

    // An unsaved file's text.
    std::fs::write(dir.join("overlay.json"), r#"{"a/b.ck": "module a.b\n\nexport fn greeting -> s : s~String\n    \"three\"\n"}"#).unwrap();
    let unsaved = built(&["build", "--overlay", "overlay.json", "main.ck", "-o", "prog"], &[]);
    assert!(!unsaved.reused());
    assert_eq!(program(&dir, &[]), (0, "three\n".into()));
    let saved = built(&build, &[]);
    assert!(!saved.reused());
    assert_eq!(program(&dir, &[]), (0, "two\n".into()));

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

/// `CHECKERS_COMPILED`: how many functions Cranelift compiled, and of how
/// many, summed over the build.
fn compiled(out: &Out) -> (usize, usize) {
    let mut n = (0, 0);
    for l in out.stderr.lines() {
        if let Some((a, b)) = l.strip_prefix("functions compiled: ").and_then(|l| l.split_once(" of ")) {
            n.0 += a.parse::<usize>().unwrap();
            n.1 += b.parse::<usize>().unwrap();
        }
    }
    assert!(n.1 > 0, "no functions compiled, of none: {}", out.stderr);
    n
}

#[test]
fn a_change_compiles_only_the_code_it_changes() {
    let dir = scratch("code");
    let build = ["build", "main.ck", "-o", "prog"];
    let counted = [("CHECKERS_COMPILED", "1")];
    let first = ckc(&dir, &build, &counted);
    assert_eq!(first.code, 0, "{}", first.stderr);
    let (n, all) = compiled(&first);
    assert_eq!(n, all, "a first build compiles every function: {}", first.stderr);

    // One function's code changes: `main`'s test.
    let main = std::fs::read_to_string(dir.join("main.ck")).unwrap();
    std::fs::write(dir.join("main.ck"), main.replace("if args == [] then Success else Failure 3", "if args != [] then Failure 4 else Success")).unwrap();
    let again = ckc(&dir, &build, &counted);
    assert_eq!(again.code, 0, "{}", again.stderr);
    let (n, all) = compiled(&again);
    assert!((1..=2).contains(&n), "{n} of {all} functions compiled for one change: {}", again.stderr);
    assert_eq!(program(&dir, &["x"]), (4, "one\n".into()));

    // The program is the one a build keeping nothing makes, byte for byte.
    let warm = std::fs::read(dir.join("prog")).unwrap();
    let cold = ckc(&dir, &["build", "--no-cache", "main.ck", "-o", "prog"], &counted);
    assert_eq!(cold.code, 0, "{}", cold.stderr);
    assert_eq!(compiled(&cold), (all, all));
    assert!(warm == std::fs::read(dir.join("prog")).unwrap(), "the program differs with code kept");

    // A definition added before the others numbers them anew: no code
    // changes, and none is compiled.
    let main = std::fs::read_to_string(dir.join("main.ck")).unwrap();
    std::fs::write(dir.join("main.ck"), main.replace("fn stray", "fn first n -> r : n~Int, r~Int\n    n + 1\n\nfn stray")).unwrap();
    let renumbered = ckc(&dir, &build, &counted);
    assert_eq!(renumbered.code, 0, "{}", renumbered.stderr);
    assert_eq!(compiled(&renumbered), (0, all), "{}", renumbered.stderr);
    assert_eq!(program(&dir, &["x"]), (4, "one\n".into()));

    // Only the last build's code is kept: one pack for the program.
    assert_eq!(std::fs::read_dir(dir.join(".checkers/code")).unwrap().count(), 1);
}

/// The program is linked under its file's name (`main`), wherever it is
/// written: the linker may write that name into it (macOS signs a program
/// with it), so a name of the moment would make each build a different
/// program. A C compiler that records the name it links as shows it on
/// every platform.
#[test]
fn a_program_is_linked_under_its_own_name() {
    let dir = scratch("linked");
    let log = dir.join("linked-as");
    let cc = dir.join("cc.sh");
    std::fs::write(
        &cc,
        format!(
            "#!/bin/sh\nprev=\nfor a in \"$@\"; do\n  if [ \"$prev\" = -o ]; then basename \"$a\" >> '{}'; fi\n  prev=$a\ndone\nexec cc \"$@\"\n",
            log.display()
        ),
    )
    .unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&cc, std::fs::Permissions::from_mode(0o755)).unwrap();
    let cc = cc.to_str().unwrap();
    std::fs::create_dir_all(dir.join("out")).unwrap();
    for args in [
        &["build", "main.ck", "-o", "prog"][..],
        &["build", "--release", "main.ck", "-o", "out/other"],
        &["build", "--no-cache", "main.ck", "-o", "out/third"],
    ] {
        let out = ckc(&dir, args, &[("CC", cc)]);
        assert_eq!(out.code, 0, "{}", out.stderr);
    }
    assert_eq!(std::fs::read_to_string(&log).unwrap(), "main\nmain\nmain\n");
    assert_eq!(program(&dir, &[]), (0, "one\n".into()));
    let entries = |d: &Path| std::fs::read_dir(d).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect::<Vec<_>>();
    let mut out = entries(&dir.join("out"));
    out.sort();
    assert_eq!(out, ["other", "third"], "nothing left of linking");
}

/// An `internal` declaration is unused only once every module of the
/// package importing its module is loaded (§9.7): which modules import it
/// is read from the package's files, and a build depends on them, but not
/// on other files beside them.
#[test]
fn internal_declarations_depend_on_the_package_modules() {
    let dir = scratch("internal");
    std::fs::write(dir.join("a/b.ck"), "module a.b\n\nexport fn greeting -> s : s~String\n    \"one\"\n\ninternal fn twice x -> y : x~Int, y~Int\n    x + x\n").unwrap();
    std::fs::write(dir.join("a/c.ck"), "module a.c\n\nimport a.b (twice)\n\nexport fn four -> y : y~Int\n    twice 2\n").unwrap();
    let build = ["build", "main.ck", "-o", "prog"];
    let first = ckc(&dir, &build, &[]);
    assert_eq!(first.code, 0, "{}", first.stderr);
    assert!(!first.report().contains("`twice`"), "{}", first.stderr);
    // What the build wrote beside the modules, and a file that isn't one,
    // change nothing it was built from.
    std::fs::write(dir.join("notes.txt"), "").unwrap();
    assert!(ckc(&dir, &build, &[]).reused());

    // `a.b` checked by itself, by a path relative to the package.
    let alone = ckc(&dir, &["check", "a/b.ck"], &[]);
    assert_eq!(alone.code, 0, "{}", alone.stderr);
    assert!(!alone.report().contains("W020"), "{}", alone.stderr);

    // No module imports `a.b` but `main`, which is loaded.
    std::fs::remove_file(dir.join("a/c.ck")).unwrap();
    let again = ckc(&dir, &build, &[]);
    assert!(!again.reused(), "{}", again.stderr);
    assert!(again.report().contains("function `twice` is never used"), "{}", again.stderr);
}
