//! `ckc build` links programs with the runtime library built with it, and
//! never another (SPEC §14, #1488): Cargo keeps older builds of
//! `libcheckers_rt.a`, in places that differ between its versions. A
//! library from another build, newer or named by `CHECKERS_RT_LIB`, is
//! never linked: it is passed over, or an error.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const PROGRAM: &str = "module main

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        terminal.print_line \"linked\" term
        pure Success
";

/// A directory with the program `main.ck`.
fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checkers-runtime-library-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.ck"), PROGRAM).unwrap();
    dir
}

/// `ckc build main.ck` in `dir`, with the `ckc` at `ckc`.
fn build(ckc: &Path, dir: &Path, rt_lib: Option<&Path>) -> Output {
    let mut cmd = Command::new(ckc);
    cmd.args(["build", "main.ck", "-o", "main"])
        .current_dir(dir)
        .env("CHECKERS_STD", Path::new(env!("CARGO_MANIFEST_DIR")).join("stdlib"))
        .env("CHECKERS_NO_CACHE", "1")
        .env_remove("CHECKERS_RT_LIB");
    if let Some(p) = rt_lib {
        cmd.env("CHECKERS_RT_LIB", p);
    }
    cmd.output().expect("run ckc")
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

/// A static library of no objects whose symbol table names another build's
/// symbol, `ck_runtime_0000000000000000`: what an older runtime library
/// looks like to `ckc`.
fn other_build(path: &Path) {
    let mut table = vec![0, 0, 0, 1, 0, 0, 0, 0];
    table.extend_from_slice(b"ck_runtime_0000000000000000\0");
    if table.len() % 2 == 1 {
        table.push(b'\n');
    }
    let mut a = b"!<arch>\n".to_vec();
    a.extend_from_slice(format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", "/", 0, 0, 0, 0, table.len()).as_bytes());
    a.extend_from_slice(&table);
    std::fs::write(path, a).unwrap();
}

#[test]
fn another_builds_library_named_is_an_error() {
    let dir = scratch("named");
    let lib = dir.join("libcheckers_rt.a");
    other_build(&lib);
    let out = build(Path::new(env!("CARGO_BIN_EXE_ckc")), &dir, Some(&lib));
    let err = text(&out.stderr);
    assert!(!out.status.success(), "{err}");
    assert!(err.contains(&format!("CHECKERS_RT_LIB names `{}`, a runtime library built for another `ckc`", lib.display())), "{err}");
    assert!(!dir.join("main").exists());
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn not_a_library_named_is_an_error() {
    let dir = scratch("not-archive");
    let lib = dir.join("libcheckers_rt.a");
    std::fs::write(&lib, "not a library\n").unwrap();
    let out = build(Path::new(env!("CARGO_BIN_EXE_ckc")), &dir, Some(&lib));
    let err = text(&out.stderr);
    assert!(!out.status.success(), "{err}");
    assert!(err.contains(&format!("CHECKERS_RT_LIB names `{}`, which is not a runtime library: not an archive", lib.display())), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A copy of `ckc` with a newer library from another build beside it, as
/// a newer Cargo leaves one: it is passed over for the one built with
/// `ckc`, where Cargo built it.
#[test]
fn newer_library_of_another_build_is_passed_over() {
    let dir = scratch("newer");
    let bin = dir.join("bin");
    std::fs::create_dir_all(&bin).unwrap();
    let ckc = bin.join("ckc");
    std::fs::copy(env!("CARGO_BIN_EXE_ckc"), &ckc).unwrap();
    other_build(&bin.join("libcheckers_rt-0000000000000000.a"));
    let out = build(&ckc, &dir, None);
    assert!(out.status.success(), "{}", text(&out.stderr));
    let run = Command::new(dir.join("main")).output().unwrap();
    assert_eq!(text(&run.stdout), "linked\n");
    let _ = std::fs::remove_dir_all(&dir);
}
