//! `split_at` cuts a piece in time and memory proportional to the piece,
//! not the sequence (SPEC §9.8): taking the first 10 elements of a
//! sequence of 1000 or of 4000 takes the same memory beyond the
//! sequence's own, at every instance. The sequence stays in use after the
//! cut, so a list's piece is copied.
//!
//! The memory is the bytes the program's objects are given
//! (`CHECKERS_ALLOCATED=1`), exact and the same in every run; the default
//! and `View`'s `split_at` take elements off with `uncons`, each giving an
//! `Option`, so their walk is measured too.

use std::path::Path;
use std::process::Command;

/// A program making a sequence of `n` elements with `make` and, where
/// `cut`, taking its first 10.
fn program(make: &str, n: usize, cut: bool) -> String {
    let piece = if cut { "Seq.len (take 10 xs)" } else { "0" };
    format!(
        "module scaling

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.array
import std.hint (blackbox)

export record Ints
    items~List Int

instance Seq Ints
    type Elem = Int
    fn uncons w
        match w.items
            []        -> None
            x :: rest -> Some (x, Ints rest)

fn ones n -> r : n~Nat, r~List Int
    decreasing n
    if n == 0 then [] else 1 :: ones (n - 1)

fn text n -> r : n~Nat, r~String
    decreasing n
    if n == 0 then \"\" else \"€\" ++ text (n - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = blackbox {n}
        let xs = {make}
        let k = {piece}
        terminal.print_line (debug (k, Seq.len xs)) sys.term
        pure Success
"
    )
}

fn allocated(dir: &Path, kind: usize, make: &str, n: usize, cut: bool) -> u64 {
    let name = format!("scaling{kind}_{n}{}", cut as u8);
    std::fs::write(dir.join(format!("{name}.ck")), program(make, n, cut)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", &name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(&name)).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let err = String::from_utf8_lossy(&out.stderr);
    err.lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap()
}

#[test]
fn a_piece_costs_its_own_length() {
    let dir = std::env::temp_dir().join(format!("checkers-split-at-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let kinds = [
        ("a list", "ones n"),
        ("an array", "array.from_list (ones n)"),
        ("a string", "text n"),
        ("a view", "View (ones n) n"),
        ("a sequence taking the default", "Ints (ones n)"),
    ];
    let mut failures = Vec::new();
    for (i, (what, make)) in kinds.iter().enumerate() {
        let extra = |n: usize| allocated(&dir, i, make, n, true) - allocated(&dir, i, make, n, false);
        let (small, large) = (extra(1000), extra(4000));
        if small != large {
            failures.push(format!("{what}: {small} bytes for 1000 elements, {large} for 4000"));
        }
    }
    std::fs::remove_dir_all(&dir).ok();
    assert!(failures.is_empty(), "taking 10 elements costs memory growing with the sequence:\n{}", failures.join("\n"));
}
