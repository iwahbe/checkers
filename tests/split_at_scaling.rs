//! `at_least` and `split_at` work in time and memory proportional to the
//! piece, not the sequence (SPEC §9.8): `if at_least 10 xs then take 10 xs
//! else …` on a sequence of 1000 or of 4000 takes the same memory beyond
//! the sequence's own, at every instance. The sequence stays in use after
//! the cut, so a list's piece is copied.
//!
//! The memory is the bytes the program's objects are given
//! (`CHECKERS_ALLOCATED=1`), exact and the same in every run; the default
//! and `View`'s functions take elements off with `uncons`, each giving an
//! `Option`, so their walk is measured too. A list's walk allocates
//! nothing, so for it the time of many guarded cuts is measured too.

use std::path::Path;
use std::process::Command;

/// A program making a sequence of `n` elements with `make` and, where
/// `cut`, taking its first 10.
fn program(make: &str, n: usize, cut: bool) -> String {
    let piece = if cut { "if at_least 10 xs then Seq.len (take 10 xs) else 0" } else { "0" };
    format!(
        "module scaling

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.array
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
        ("an array", "array.from (ones n)"),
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
    assert!(failures.is_empty(), "taking 10 elements after `at_least` costs memory growing with the sequence:\n{}", failures.join("\n"));
}

/// A program making a list of `n` elements and then, 20000 times, taking
/// its first 3 after `at_least 3`, in a loop the optimizer can't drop.
fn guarded_loop(n: usize) -> String {
    format!(
        "module guarded

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn ones n -> r : n~Nat, r~List Int
    decreasing n
    if n == 0 then [] else 1 :: ones (n - 1)

fn cuts k xs acc -> r : k~Nat, xs~List Int, acc~Nat, r~Nat
    decreasing k
    if k == 0
        acc
    else
        let ys = blackbox xs
        let m = if at_least 3 ys then Seq.len (take 3 ys) else 0
        cuts (k - 1) xs (acc + m)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = ones (blackbox {n})
        terminal.print_line (debug (cuts 20000 xs 0)) sys.term
        pure Success
"
    )
}

/// The least of 5 runs' times, in milliseconds, of the program built from
/// `guarded_loop(n)`.
fn loop_time(dir: &Path, n: usize) -> f64 {
    let name = format!("guarded{n}");
    std::fs::write(dir.join(format!("{name}.ck")), guarded_loop(n)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", &name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (0..5)
        .map(|_| {
            let started = std::time::Instant::now();
            let out = Command::new(dir.join(&name)).env("CHECKERS_THREADS", "1").output().expect("run the program");
            assert!(out.status.success(), "{name} failed");
            started.elapsed().as_secs_f64() * 1000.0
        })
        .fold(f64::INFINITY, f64::min)
}

#[test]
fn at_least_on_a_list_walks_only_what_it_counts() {
    let dir = std::env::temp_dir().join(format!("checkers-at-least-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Walking the whole list each time would take 20000 × n steps: about
    // four times as long for the larger list.
    let (small, large) = (loop_time(&dir, 2000), loop_time(&dir, 8000));
    std::fs::remove_dir_all(&dir).ok();
    assert!(large < 2.0 * small.max(20.0), "20000 guarded cuts took {small:.0} ms on 2000 elements, {large:.0} ms on 8000");
}
