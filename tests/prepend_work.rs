//! `a ++ b` where this is the last use of `b` but not of `a` writes `a`'s
//! elements in front of `b`'s in `b`'s own memory, when no one else holds
//! `b` and it has room (SPEC §14): `"-" ++ s` on a string built a piece at
//! a time gives its objects no memory at all.
//!
//! The work is measured as the bytes of memory the program's objects are
//! given (`CHECKERS_ALLOCATED=1`), not as time: it is exact and the same in
//! every run. The program putting `"-"` in front of the value gives its
//! objects exactly as much memory as the one that doesn't.

use std::path::Path;
use std::process::Command;

/// A program building a value of type `ty` from `n` pieces `piece` (a
/// recursion appending each after the call, so the value has room), then
/// `front ++` it, and printing its length (`len`, of `v`).
fn program(ty: &str, empty: &str, piece: &str, front: &str, len: &str) -> String {
    format!(
        "module front

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.string (debug)
import std.hint (blackbox)

fn build n -> r : n~Nat, r~{ty}
    if n == 0 then {empty} else build (n - 1) ++ {piece}

fn length v -> k : v~{ty}, k~Nat
    {len}

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (length ({front}build (blackbox 1000)))) sys.term
        pure Success
"
    )
}

/// The program's output and the bytes of memory its objects are given.
fn run(dir: &Path, name: &str, src: &str) -> (String, u64) {
    std::fs::write(dir.join(format!("{name}.ck")), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(name)).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let err = String::from_utf8_lossy(&out.stderr);
    let bytes = err
        .lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap();
    (String::from_utf8_lossy(&out.stdout).trim().to_string(), bytes)
}

/// `front ++` the built value allocates nothing: the same memory as without
/// it, and a length `added` more.
fn assert_in_place(name: &str, ty: &str, empty: &str, piece: &str, front: &str, added: usize, len: &str) {
    let dir = std::env::temp_dir().join(format!("checkers-prepend-work-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (plain, plain_bytes) = run(&dir, "plain", &program(ty, empty, piece, "", len));
    let (put, put_bytes) = run(&dir, "front", &program(ty, empty, piece, &format!("{front} ++ "), len));
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(put.parse::<usize>().unwrap(), plain.parse::<usize>().unwrap() + added, "{name}");
    assert_eq!(put_bytes, plain_bytes, "{name}: `{front} ++` gave its objects {} more bytes", put_bytes as i64 - plain_bytes as i64);
}

#[test]
fn strings() {
    assert_in_place("strings", "String", "\"\"", "\"ab\"", "\"-\"", 1, "len v.bytes");
}

#[test]
fn bytes() {
    assert_in_place("bytes", "Bytes", "b\"\"", "b\"ab\"", "b\"<>\"", 2, "len v");
}

#[test]
fn arrays() {
    assert_in_place("arrays", "Array Int", "array.from []", "array.from [300, 7]", "array.from [300]", 1, "len v");
}
