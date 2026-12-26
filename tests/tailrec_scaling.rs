//! `++` after a recursive call, made tail recursion (SPEC §14, `f.acc`),
//! does work in proportion to the result: four times the pieces take about
//! four times the memory, not sixteen, for strings, bytes, arrays and lists,
//! with the call on either side of `++`.
//!
//! The work is measured as the bytes of memory the program's objects are
//! given (`CHECKERS_ALLOCATED=1`), not as time: it is exact and the same in
//! every run, where the time of a run of a few milliseconds isn't (#961).
//! Each `++` that copies a value copies it into memory it is given, new or
//! grown, so copying the value so far at each step shows as quadratic memory.

use std::path::Path;
use std::process::Command;

/// A program appending `n` pieces after a recursive call (or, `right`,
/// before it). `ty` is the type, `base` the base case's value, `piece` the
/// piece and `len` the length of a value `v` of the type. The count goes
/// through `blackbox`, so the pieces are appended when the program runs, not
/// when it is compiled.
fn program(ty: &str, base: &str, piece: &str, len: &str, right: bool, n: usize) -> String {
    let step = if right { "piece ++ build (n - 1) piece" } else { "build (n - 1) piece ++ piece" };
    format!(
        "module grow

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.string
import std.string (debug)
import std.hint (blackbox)

fn build n piece -> r : n~Nat, piece~{ty}, r~{ty}
    if n == 0 then {base} else {step}

fn length v -> k : v~{ty}, k~Nat
    {len}

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (length (build (blackbox {n}) {piece}))) sys.term
        pure Success
"
    )
}

/// The bytes of memory the program for `n` pieces gives its objects.
fn allocated(dir: &Path, case: &Case, n: usize) -> u64 {
    let name = format!("{}{n}", case.name);
    std::fs::write(dir.join(format!("{name}.ck")), program(case.ty, case.base, case.piece, case.len, case.right, n)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", &name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(&name)).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let (shown, err) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(shown.trim(), (case.each * (n + case.base_len)).to_string(), "{name}: {err}");
    err.lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap()
}

struct Case {
    name: &'static str,
    ty: &'static str,
    base: &'static str,
    /// The base case's length, in pieces.
    base_len: usize,
    piece: &'static str,
    /// A piece's length.
    each: usize,
    len: &'static str,
    /// The call on the right of `++`.
    right: bool,
}

/// A string's, bytes' or array's accumulator for `f xs ++ s` (the call on
/// the left) is the value so far, reversed, in memory that doubles as it
/// grows, each piece written in place: the program gives its objects less
/// than four times the result's bytes. A list of the pieces would take a
/// cell of 32 bytes for each piece of 2 bytes, sixteen times them.
fn assert_compact(case: Case, n: usize) {
    let dir = std::env::temp_dir().join(format!("checkers-tailrec-compact-{}-{}", std::process::id(), case.name));
    std::fs::create_dir_all(&dir).unwrap();
    let a = allocated(&dir, &case, n);
    let _ = std::fs::remove_dir_all(&dir);
    let result = (case.each * (n + case.base_len)) as u64;
    assert!(a < 4 * result, "{}: {n} pieces, {result} bytes, allocated {a} bytes", case.name);
}

/// Four times the pieces may take at most eight times the memory: work
/// that copies the value so far at each step takes sixteen times, and work
/// in proportion to the result four, or up to eight where memory that
/// doubles as it grows happens to double once more.
fn assert_linear(case: Case, small: usize) {
    let dir = std::env::temp_dir().join(format!("checkers-tailrec-scaling-{}-{}", std::process::id(), case.name));
    std::fs::create_dir_all(&dir).unwrap();
    let a_small = allocated(&dir, &case, small);
    let a_large = allocated(&dir, &case, 4 * small);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(a_large < 8 * a_small, "{}: {small} pieces allocated {a_small} bytes, {} allocated {a_large}", case.name, 4 * small);
}

#[test]
fn strings() {
    assert_linear(Case { name: "strings", ty: "String", base: "\"\"", base_len: 0, piece: "\"ab\"", each: 2, len: "len v.bytes", right: false }, 2000);
}

#[test]
fn strings_right() {
    assert_linear(Case { name: "strings_right", ty: "String", base: "\"\"", base_len: 0, piece: "\"ab\"", each: 2, len: "len v.bytes", right: true }, 2000);
}

#[test]
fn bytes() {
    let piece = "(string.bytes \"ab\")";
    assert_linear(Case { name: "bytes", ty: "Bytes", base: "piece", base_len: 1, piece, each: 2, len: "len v", right: false }, 2000);
}

#[test]
fn bytes_right() {
    let piece = "(string.bytes \"ab\")";
    assert_linear(Case { name: "bytes_right", ty: "Bytes", base: "piece", base_len: 1, piece, each: 2, len: "len v", right: true }, 2000);
}

#[test]
fn arrays() {
    let piece = "(array.from [300, 7])";
    assert_linear(Case { name: "arrays", ty: "Array Int", base: "array.from []", base_len: 0, piece, each: 2, len: "len v", right: false }, 2000);
}

#[test]
fn arrays_right() {
    let piece = "(array.from [300, 7])";
    assert_linear(Case { name: "arrays_right", ty: "Array Int", base: "array.from []", base_len: 0, piece, each: 2, len: "len v", right: true }, 2000);
}

#[test]
fn lists() {
    assert_linear(Case { name: "lists", ty: "List Nat", base: "piece", base_len: 1, piece: "[1, 2]", each: 2, len: "len v", right: false }, 2000);
}

#[test]
fn lists_right() {
    assert_linear(Case { name: "lists_right", ty: "List Nat", base: "piece", base_len: 1, piece: "[1, 2]", each: 2, len: "len v", right: true }, 2000);
}

#[test]
fn strings_compact() {
    assert_compact(Case { name: "strings_compact", ty: "String", base: "\"\"", base_len: 0, piece: "\"ab\"", each: 2, len: "len v.bytes", right: false }, 20000);
}

#[test]
fn bytes_compact() {
    let piece = "(string.bytes \"ab\")";
    assert_compact(Case { name: "bytes_compact", ty: "Bytes", base: "piece", base_len: 1, piece, each: 2, len: "len v", right: false }, 20000);
}

/// The piece made after the call (`build (n - 1) ++ mark n`), by code that
/// can neither fail nor be seen, is made before it instead, so the
/// recursion is tail recursion too: ten million steps run in constant
/// stack, where the recursion would need more than its 256 MiB.
#[test]
fn moved_piece_runs_in_constant_stack() {
    let dir = std::env::temp_dir().join(format!("checkers-tailrec-moved-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src = "module moved

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn mark n -> s : n~Nat, s~String
    if n % 3 == 0 then \"x\" else \".\"

fn build n -> r : n~Nat, r~String
    if n == 0 then \"\" else build (n - 1) ++ mark n

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (len (build (blackbox 10000000)).bytes)) sys.term
        pure Success
";
    std::fs::write(dir.join("moved.ck"), src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc")).args(["build", "moved.ck", "-o", "moved"]).current_dir(&dir).env("CHECKERS_NO_CACHE", "1").output().expect("run ckc");
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join("moved")).env("CHECKERS_THREADS", "1").output().expect("run the program");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "10000000", "{}", String::from_utf8_lossy(&out.stderr));
}
