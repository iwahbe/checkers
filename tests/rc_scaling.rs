//! Inserting reference counting (SPEC §14) does work in proportion to the
//! code: four times the code takes about four times the steps, not sixteen.
//!
//! The work is counted as the nodes of code the pass visits
//! (`CHECKERS_RC_STEPS=1`), not timed: the count is exact and the same in
//! every run. Each program is the standard library's code, the same in
//! each, and `n` pieces; what the pieces add is compared.

use std::path::Path;
use std::process::Command;

/// The program's top and its `main`, calling `call`.
fn program(name: &str, body: &str, call: &str) -> String {
    format!(
        "module {name}

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

{body}
export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug ({call})) sys.term
        pure Success
"
    )
}

/// `n` `match`es, each inside an arm of the one before, whose other arm
/// builds a list cell: the arm doesn't use the list matched on, so the cell
/// is built in its memory, `n` levels deep. Placing a cell must not walk
/// again what the levels below hold.
fn nested(n: usize) -> String {
    let ind = |k: usize| "    ".repeat(k);
    let mut body = String::from("fn nest xs ys -> r : xs~List Nat, ys~List Nat, r~List Nat\n    match xs\n        [] -> ys\n        a0 :: t0 ->\n");
    for i in 0..n {
        let k = 3 + 2 * i;
        body += &format!("{}match t{i}\n{}[] -> a{i} :: ys\n{}a{} :: t{} ->\n", ind(k), ind(k + 1), ind(k + 1), i + 1, i + 1);
    }
    body += &format!("{}a{n} :: t{n}\n", ind(3 + 2 * n));
    program("nested", &body, "nest (blackbox [1, 2, 3]) [4]")
}

/// `n` functions, each passing a list on to the one before: the first
/// returns it, so each must own it. What is learned of one function must
/// not make every function's code be looked at again.
fn chain(n: usize) -> String {
    let mut body = String::from("fn f0 n x -> r : n~Nat, x~List Nat, r~List Nat\n    x\n\n");
    for k in 1..=n {
        body += &format!(
            "fn f{k} n x -> r : n~Nat, x~List Nat, r~List Nat\n    decreasing n\n    if n == 0 then f{} 2 x else f{k} (n - 1) x\n\n",
            k - 1
        );
    }
    program("chain", &body, &format!("f{n} (blackbox 2) [1, 2]"))
}

/// The steps reference counting takes to build `source`, in a directory of
/// its own (so that no values known from another build are reused).
fn steps(dir: &Path, std_cache: &Path, name: &str, source: &str) -> u64 {
    let dir = dir.join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.ck"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "--no-cache", "main.ck", "-o", "main"])
        .current_dir(&dir)
        .env("CHECKERS_STD_CACHE", std_cache)
        .env("CHECKERS_RC_STEPS", "1")
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{name}: {err}{}", String::from_utf8_lossy(&out.stdout));
    let counts: Vec<u64> = err.lines().filter_map(|l| l.strip_prefix("reference counting: ")?.strip_suffix(" steps")?.parse().ok()).collect();
    assert!(!counts.is_empty(), "{name}: no steps counted in\n{err}");
    counts.iter().sum()
}

/// What `n` and `4 n` pieces add to the steps: at most six times as much
/// for four times the pieces (quadratic work takes sixteen).
fn assert_linear(name: &str, n: usize, source: fn(usize) -> String) {
    let dir = std::env::temp_dir().join(format!("checkers-rc-scaling-{}-{name}", std::process::id()));
    let std_cache = dir.join("std-cache");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&std_cache).unwrap();
    // The standard library's checks are run once, so the builds below do
    // the same work for it.
    steps(&dir, &std_cache, "first", &source(0));
    let none = steps(&dir, &std_cache, "none", &source(0));
    let small = steps(&dir, &std_cache, "small", &source(n)) - none;
    let large = steps(&dir, &std_cache, "large", &source(4 * n)) - none;
    let _ = std::fs::remove_dir_all(&dir);
    assert!(large <= 6 * small, "{name}: {n} pieces took {small} steps, {} took {large}", 4 * n);
}

#[test]
fn reusing_cells_in_nested_matches_takes_linear_work() {
    assert_linear("nested", 25, nested);
}

#[test]
fn borrowing_along_a_chain_of_calls_takes_linear_work() {
    assert_linear("chain", 25, chain);
}
