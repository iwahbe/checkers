//! A list's `++` keeps the cells of a left list no one else refers to
//! (SPEC §14): `reverse xs ++ tail`, on an `xs` no one else holds,
//! allocates nothing beyond what `reverse xs` alone does. A left list
//! someone else holds is copied, cell for cell, and both lists stay right.
//!
//! Measured as the bytes of memory the program's objects are given
//! (`CHECKERS_ALLOCATED=1`, exact with `CHECKERS_THREADS=1`), the same in
//! every run. Each program is built for `n` and `2 n` elements, and what the
//! extra `n` elements cost is compared: the costs that don't grow with the
//! list (the runtime's, printing) cancel out.

use std::path::Path;
use std::process::Command;

/// A program building a list of `n` elements, reversing it, and doing `op`
/// with the reversed list `ys`, printing `shown`. Or, where `op` starts with
/// `fn `, a program with that function `build`, printing what `shown` is
/// of `build n` (made tail recursion, SPEC §14).
fn program(op: &str, shown: &str, n: usize) -> String {
    if op.starts_with("fn ") {
        return format!(
            "module reuse

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

# `k`, `k - 1`, …, `1` in front of `acc`, built when the program runs.
fn down k acc -> r : k~Nat, acc~List Nat, r~List Nat
    decreasing k
    if k == 0 then acc else down (k - 1) (k :: acc)

{op}

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let r = build (blackbox {n})
        terminal.print_line {shown} sys.term
        pure Success
"
        );
    }
    format!(
        "module reuse

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.list
import std.string (debug)
import std.hint (blackbox)

fn upto k acc -> r : k~Nat, acc~List Int, r~List Int
    decreasing k
    if k == 0 then acc else upto (k - 1) (k :: acc)

# The elements' positions matter: a list in another order gives another.
fn digest xs -> h : xs~List Int, h~Int
    list.foldl (\\acc x -> (acc * 31 + x) % 1000003) 0 xs

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let ys = list.reverse (upto (blackbox {n}) [])
        {op}
        terminal.print_line {shown} sys.term
        pure Success
"
    )
}

/// What the program prints, and the bytes of memory it gives its objects.
fn run(dir: &Path, name: &str, op: &str, shown: &str, n: usize) -> (String, u64) {
    let name = format!("{name}{n}");
    std::fs::write(dir.join(format!("{name}.ck")), program(op, shown, n)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", &name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(&name))
        .env("CHECKERS_THREADS", "1")
        .env("CHECKERS_ALLOCATED", "1")
        .env("CHECKERS_RC_CHECK", "1")
        .output()
        .expect("run the program");
    let (shown, err) = (String::from_utf8_lossy(&out.stdout).trim().to_string(), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{name}: {shown}\n{err}");
    let bytes = err
        .lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap();
    (shown, bytes)
}

/// What `n` more elements cost the program, and what it prints for `n`.
fn per(dir: &Path, name: &str, op: &str, shown: &str, n: usize) -> (String, u64) {
    let (out, small) = run(dir, name, op, shown, n);
    let (_, large) = run(dir, name, op, shown, 2 * n);
    (out, large - small)
}

/// The digest of `n`, `n - 1`, …, `1`, then `after`.
fn digest(n: i64, after: &[i64]) -> i64 {
    (1..=n).rev().chain(after.iter().copied()).fold(0, |acc, x| (acc * 31 + x) % 1000003)
}

const N: usize = 10_000;

#[test]
fn unshared_left_list_is_reused() {
    let dir = std::env::temp_dir().join(format!("checkers-list-append-reuse-{}-unshared", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // `reverse xs` alone, and then `++ [0, -1]`: the same cost per element.
    let (_, alone) = per(&dir, "alone", "let r = ys", "(debug (len r))", N);
    let (out, appended) = per(&dir, "appended", "let r = ys ++ [0, -1]", "(debug (len r, digest r))", N);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out, format!("({}, {})", N + 2, digest(N as i64, &[0, -1])));
    assert_eq!(appended, alone, "`reverse xs ++ [0, -1]` allocated {appended} bytes per {N} more elements, `reverse xs` alone {alone}");
}

#[test]
fn shared_left_list_is_copied() {
    let dir = std::env::temp_dir().join(format!("checkers-list-append-reuse-{}-shared", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (_, alone) = per(&dir, "alone", "let r = ys", "(debug (len r))", N);
    // `ys` used again after `++`: its cells copied, once, and it unchanged.
    let (out, appended) = per(&dir, "shared", "let r = ys ++ [0, -1]", "(debug (len r, digest r, len ys, digest ys))", N);
    let _ = std::fs::remove_dir_all(&dir);
    let n = N as i64;
    assert_eq!(out, format!("({}, {}, {N}, {})", N + 2, digest(n, &[0, -1]), digest(n, &[])));
    assert_eq!(appended, 2 * alone, "a shared `ys ++ [0, -1]` allocated {appended} bytes per {N} more elements, `reverse xs` alone {alone}");
}

/// Each step's piece, built for it, no one else holds: `f.acc` puts its
/// cells in the result, so `build` allocates only its pieces, as the sum of
/// their lengths does (and, with the call on the right, the list of pieces
/// it keeps).
fn tailrec_pieces(name: &str, step: &str) {
    let dir = std::env::temp_dir().join(format!("checkers-list-append-reuse-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let sum = "fn build n -> r : n~Nat, r~Nat
    let p = down 2 [n]
    if n == 0 then 0 else len p + build (n - 1)";
    let (_, alone) = per(&dir, "sum", sum, "(debug r)", N);
    let build = format!(
        "fn build n -> r : n~Nat, r~List Nat
    let p = down 2 [n]
    if n == 0 then [] else {step}"
    );
    let (out, appended) = per(&dir, name, &build, "(debug (len r, r))", 3);
    let (_, appended_n) = per(&dir, name, &build, "(debug (len r))", N);
    let _ = std::fs::remove_dir_all(&dir);
    let expected = if name.ends_with("left") { "(9, [1, 2, 1, 1, 2, 2, 1, 2, 3])" } else { "(9, [1, 2, 3, 1, 2, 2, 1, 2, 1])" };
    assert_eq!(out, expected);
    assert!(appended < alone, "the pieces of 3 more steps took {appended} bytes");
    // With the call on the right, the accumulator is a list of the pieces:
    // a cell per piece, a third of a piece of three cells.
    let expected = if name.ends_with("left") { alone } else { alone + alone / 3 };
    assert_eq!(appended_n, expected, "`{step}` allocated {appended_n} bytes per {N} more steps, its pieces alone {alone}");
}

#[test]
fn tailrec_pieces_left() {
    tailrec_pieces("pieces_left", "build (n - 1) ++ p");
}

#[test]
fn tailrec_pieces_right() {
    tailrec_pieces("pieces_right", "p ++ build (n - 1)");
}
