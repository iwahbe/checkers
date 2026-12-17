//! A bound on an index into a table (a constant `array.from` of a list
//! literal) needs only the table's length, which every query has: the
//! work Z3 does to prove it doesn't grow with the table. The table's
//! elements are given only where a query without them can't decide its
//! goal (SPEC §7.2). A query for a model doesn't grow with it either: the
//! table is its length and a function of the index, not a sequence Z3
//! would build element by element.

use std::path::Path;
use std::process::Command;

/// A binary search over a table of `n` sorted numbers: each of its
/// obligations (`hi <= len T`, `mid < len T`, the measure) is about
/// indices alone.
fn source(n: usize) -> String {
    let elems: Vec<String> = (0..n).map(|i| (3 * i).to_string()).collect();
    format!(
        "module search

import std.collection.array

let T = array.from [{}]

export fn has x -> r : x~Int, r~Bool
    find x 0 (len T)

fn find x lo hi -> r : x~Int, lo~Nat, hi~Nat, lo <= hi, hi <= len T, r~Bool
    if lo < hi
        let mid = lo + (hi - lo) / 2
        if T[mid] == x
            True
        else if x < T[mid]
            find x lo mid
        else
            find x (mid + 1) hi
    else
        False

lemma finds_only_members
    ensures has 27 and not (has 28)
",
        elems.join(", ")
    )
}

/// Z3's answer to each query checking `source` asked, and the work it
/// used, the standard library's being kept in `std_cache` (proved by an
/// earlier run).
fn work(dir: &Path, std_cache: &Path, source: &str) -> Work {
    std::fs::write(dir.join("search.ck"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["check", "--no-cache", "search.ck"])
        .current_dir(dir)
        .env("CHECKERS_STD_CACHE", std_cache)
        .env("CHECKERS_SMT_TIME", "1")
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}{}", String::from_utf8_lossy(&out.stdout));
    err.lines()
        .filter_map(|l| {
            let mut words = l.strip_prefix("smt ")?.split_whitespace();
            let said = words.nth(4)?.to_string();
            let used = l.split(" used ").nth(1)?.split_whitespace().next()?.parse().ok()?;
            Some((said, used))
        })
        .collect()
}

/// Z3's answers to a check's queries, each with the work it used.
type Work = Vec<(String, u64)>;

/// The same search, with the table an argument: `find` is given it, and
/// `has`'s precondition and a branch's condition call `find` on it.
fn source_given(n: usize) -> String {
    let elems: Vec<String> = (0..n).map(|i| (3 * i).to_string()).collect();
    format!(
        "module search

import std.collection.array

let T = array.from [{}]

fn find xs x lo hi -> r : xs~Array Int, x~Int, lo~Nat, hi~Nat, lo <= hi, hi <= len xs, r~Bool
    if lo < hi
        let mid = lo + (hi - lo) / 2
        if xs[mid] == x
            True
        else if x < xs[mid]
            find xs x lo mid
        else
            find xs x (mid + 1) hi
    else
        False

fn has x -> r : x~Int, find T x 0 (len T), r~Int
    x

fn small x -> r : x~Int, r~Int
    if find T x 0 (len T)
        if x < 5
            has x
        else
            has (x + 1 - 1)
    else
        0
",
        elems.join(", ")
    )
}

/// What Z3 answered checking `source` at a table of 10 and one of 3000,
/// in directory `name` of its own.
fn small_and_large(name: &str) -> (Work, Work) {
    small_and_large_of(name, source)
}

/// What Z3 answered checking the program `source` makes at a table of 10
/// and one of 3000, in directory `name` of its own.
fn small_and_large_of(name: &str, source: fn(usize) -> String) -> (Work, Work) {
    let dir = std::env::temp_dir().join(format!("checkers-{name}-{}", std::process::id()));
    let std_cache = dir.join("std-cache");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&std_cache).unwrap();
    // The standard library proved once, so the runs below ask only the
    // program's queries.
    work(&dir, &std_cache, &source(10));
    let small = work(&dir, &std_cache, &source(10));
    let large = work(&dir, &std_cache, &source(3000));
    let _ = std::fs::remove_dir_all(&dir);
    (small, large)
}

#[test]
fn bounds_on_a_table_cost_what_its_length_does() {
    let (small, large) = small_and_large("table-work");
    // The proofs: the same queries, but for the table's length and
    // elements, so a little more work for a longer numeral, never the
    // table's elements.
    let proofs = |w: &[(String, u64)]| -> (usize, u64) {
        let p: Vec<u64> = w.iter().filter(|(a, _)| a == "unsat").map(|(_, u)| *u).collect();
        (p.len(), p.iter().sum())
    };
    let ((ns, s), (nl, l)) = (proofs(&small), proofs(&large));
    assert_eq!(ns, nl, "a table of 10 has {ns} proofs, one of 3000 {nl}: {small:?}, {large:?}");
    assert!(l <= 2 * s.max(10_000), "the proofs about a table of 10 took {s} work, one of 3000 {l}: {large:?}");
}

/// A query for a model (whether a branch is reached, whether a
/// function's conditions can hold, a guessed measure that's wrong) has
/// the table's length and elements as numbers, not a sequence of that
/// length for Z3 to build: its work doesn't grow with the table either.
#[test]
fn models_with_a_table_cost_what_its_length_does() {
    let (small, large) = small_and_large("table-models");
    let models = |w: &[(String, u64)]| -> (usize, u64) {
        let m: Vec<u64> = w.iter().filter(|(a, _)| a != "unsat").map(|(_, u)| *u).collect();
        (m.len(), m.iter().sum())
    };
    let ((ns, s), (nl, l)) = (models(&small), models(&large));
    assert_eq!(ns, nl, "a table of 10 has {ns} queries for a model, one of 3000 {nl}: {small:?}, {large:?}");
    assert!(large.iter().all(|(a, _)| a != "unknown"), "Z3 found no answer with a table of 3000: {large:?}");
    assert!(l <= 2 * s.max(10_000), "the queries for a model with a table of 10 took {s} work, with one of 3000 {l}: {large:?}");
}

/// A table given to a function (`find T x 0 (len T)`) is the function at
/// that table, so the queries for a model (whether `has`'s conditions can
/// hold, whether each branch is reached) have its length and elements, not
/// a sequence: their work doesn't grow with the table either.
#[test]
fn a_table_given_to_a_function_costs_what_its_length_does() {
    let (small, large) = small_and_large_of("table-given", source_given);
    let models = |w: &[(String, u64)]| -> (usize, u64) {
        let m: Vec<u64> = w.iter().filter(|(a, _)| a != "unsat").map(|(_, u)| *u).collect();
        (m.len(), m.iter().sum())
    };
    let ((ns, s), (nl, l)) = (models(&small), models(&large));
    assert_eq!(ns, nl, "a table of 10 has {ns} queries for a model, one of 3000 {nl}: {small:?}, {large:?}");
    assert!(large.iter().all(|(a, _)| a != "unknown"), "Z3 found no answer with a table of 3000: {large:?}");
    assert!(l <= 2 * s.max(10_000), "the queries for a model with a table of 10 took {s} work, with one of 3000 {l}: {large:?}");
}
