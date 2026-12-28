//! `std.collection.set` costs what SPEC §16.3 says, measured as the bytes of memory a
//! program's objects are given (`CHECKERS_ALLOCATED=1`), not as time: it is
//! exact and the same in every run (#961).
//!
//! - A full walk with `x :: rest` (`uncons`) does work in proportion to the
//!   set: each node is turned into a step of the path once.
//! - Building a set from a list in increasing order does too.
//! - `insert` copies a path from the root, so its memory grows with the
//!   set's depth, logarithmically: sixteen times the elements cost each
//!   insertion well under twice the memory, where work in proportion to the
//!   set would cost sixteen times.
//! - `member` searches without building anything.
//! - `take` and `drop` cut a set by rank (`Seq.Piece` is `Set a`), copying
//!   paths as `insert` does.

use std::path::Path;
use std::process::Command;

/// The program: its first argument says what to do with a set of the even
/// numbers below `2 * n`, `n` being 1000 times the number of arguments after
/// it, so nothing is known when compiling. `b` builds it only, `w` walks it,
/// `i` puts in each of 1000 odd numbers, one at a time into the same set,
/// `m` looks for 1000 even numbers, and `t` cuts the set in the middle
/// 1000 times, with `take` and `drop`.
const PROGRAM: &str = "module scale

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.list
import std.collection.set (Set)
import std.collection.set
import std.string (debug)

# The even numbers below `2 * n`, in increasing order.
fn evens i n -> r : i~Nat, n~Nat, r~List Int
    decreasing n
    if n == 0 then [] else 2 * i :: evens (i + 1) (n - 1)

# How many elements a walk from the smallest finds.
fn walk s -> r : s~Set Int, r~Nat
    match s
        _ :: rest -> 1 + walk rest
        []        -> 0

# The sizes of `s` with each of `k` odd numbers put in on its own.
fn inserts s k -> r : s~Set Int, k~Nat, r~Nat
    if k == 0 then 0 else Seq.len (set.insert (2 * k + 1) s) + inserts s (k - 1)

# How many of `k` even numbers are in `s`.
fn members s k -> r : s~Set Int, k~Nat, r~Nat
    if k == 0 then 0 else (if set.member (2 * k) s then 1 else 0) + members s (k - 1)

# The sizes of `k` halves of `s`, cut with `take` and `drop`.
fn halves s k -> r : s~Set Int, k~Nat, r~Nat
    let m = Seq.len s / 2
    if k == 0 or not (at_least m s) then 0 else Seq.len (take m s) + Seq.len (drop m s) + halves s (k - 1)

fn run mode s -> r : mode~Bytes, s~Set Int, r~Nat
    match mode
        b\"w\" -> walk s
        b\"i\" -> inserts s 1000
        b\"m\" -> members s 1000
        b\"t\" -> halves s 1000
        _    -> 0

# The size of the set for the arguments after the first, and what the
# first says to do with it counted.
fn count args -> r : args~List Bytes, r~Nat
    match args
        mode :: rest ->
            let s = set.from (evens 0 (1000 * len rest))
            Seq.len s + run mode s
        []           -> 0

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (count args)) sys.term
        pure Success
";

/// The bytes the program gives its objects, doing `mode` on a set of
/// `1000 * scale` elements, and what it prints.
fn allocated(program: &Path, mode: &str, scale: usize) -> (u64, String) {
    let mut args = vec![mode.to_string()];
    args.extend((0..scale).map(|_| "x".to_string()));
    let out = Command::new(program).args(&args).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let (shown, err) = (String::from_utf8_lossy(&out.stdout).trim().to_string(), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{mode} {scale}: {shown}{err}");
    let bytes = err
        .lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{mode} {scale}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap();
    (bytes, shown)
}

#[test]
fn set_costs() {
    let dir = std::env::temp_dir().join(format!("checkers-set-scaling-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("scale.ck"), PROGRAM).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "scale.ck", "-o", "scale"])
        .current_dir(&dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let program = dir.join("scale");
    let (small, large) = (1, 16);
    // What each run prints: the set's size, and what its work counted.
    let built = |scale: usize| allocated(&program, "b", scale);
    let (b_small, shown) = built(small);
    assert_eq!(shown, "1000");
    let (b_large, shown) = built(large);
    assert_eq!(shown, "16000");
    // Building: sixteen times the elements, at most eighteen times the
    // memory (in proportion to n log n it would be over twenty).
    assert!(b_large < 18 * b_small, "building: {b_small} bytes for 1000 elements, {b_large} for 16000");
    // Walking: the same memory for each element at both sizes.
    let (w_small, shown) = allocated(&program, "w", small);
    assert_eq!(shown, "2000");
    let (w_large, shown) = allocated(&program, "w", large);
    assert_eq!(shown, "32000");
    let (walk_small, walk_large) = (w_small - b_small, w_large - b_large);
    assert!(walk_small > 0 && 16 * walk_small * 9 <= walk_large * 10 && walk_large * 9 <= 16 * walk_small * 10, "walking: {walk_small} bytes for 1000 elements, {walk_large} for 16000");
    // Inserting: each of the 1000 insertions costs under twice as much in
    // a set sixteen times larger.
    let (i_small, shown) = allocated(&program, "i", small);
    assert_eq!(shown, (1000 + 1000 * 1001).to_string());
    let (i_large, shown) = allocated(&program, "i", large);
    assert_eq!(shown, (16000 + 1000 * 16001).to_string());
    let (insert_small, insert_large) = (i_small - b_small, i_large - b_large);
    assert!(insert_small > 0 && insert_large < 2 * insert_small, "inserting: {insert_small} bytes in a set of 1000, {insert_large} in one of 16000");
    // Cutting: each cut in a set sixteen times larger costs under twice
    // as much.
    let (t_small, shown) = allocated(&program, "t", small);
    assert_eq!(shown, (1000 + 1000 * 1000).to_string());
    let (t_large, shown) = allocated(&program, "t", large);
    assert_eq!(shown, (16000 + 1000 * 16000).to_string());
    let (cut_small, cut_large) = (t_small - b_small, t_large - b_large);
    assert!(cut_small > 0 && cut_large < 2 * cut_small, "cutting: {cut_small} bytes in a set of 1000, {cut_large} in one of 16000");
    // Looking up: nothing.
    let (m_small, shown) = allocated(&program, "m", small);
    assert_eq!(shown, "1999");
    let (m_large, shown) = allocated(&program, "m", large);
    assert_eq!(shown, "17000");
    assert_eq!((m_small, m_large), (b_small, b_large), "looking up gives objects memory");
    let _ = std::fs::remove_dir_all(&dir);
}
