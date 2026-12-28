//! Unrolling a recursion in a release build (SPEC §8.9 *Unrolling*) does
//! work in proportion to the copies it makes: four times the copies take
//! about four times the steps, not sixteen. Each copy is made in the code
//! of the one before, so it is as deep in their chain as there are copies
//! before it; deciding a copy must not walk that chain.
//!
//! The work is counted as the copies looked at while deciding copies
//! (`CHECKERS_SPEC_STEPS=1`), not timed: the count is exact and the same in
//! every run. Each program is the standard library's code, the same in
//! each, and a recursion `n` deep; what the recursion adds is compared.

use std::path::Path;
use std::process::Command;

/// `walk n x`, whose `n` is known: a release build makes a copy for each
/// `n` down to 0, each in the code of the one before.
fn walk(n: usize) -> String {
    format!(
        "module walk

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.hint (blackbox)

fn walk n x -> r : n~Nat, x~Int, r~Int
    decreasing n
    if n == 0 then x else walk (n - 1) (x * 3 + n)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    pure (if walk {n} (blackbox 1) == 0 then Failure 1 else Success)
"
    )
}

/// The steps specialization takes to build `source` in a release build, in
/// a directory of its own (so that no values known from another build are
/// reused).
fn steps(dir: &Path, std_cache: &Path, name: &str, source: &str) -> u64 {
    let dir = dir.join(name);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("walk.ck"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "--no-cache", "--release", "walk.ck", "-o", "walk"])
        .current_dir(&dir)
        .env("CHECKERS_STD_CACHE", std_cache)
        .env("CHECKERS_SPEC_STEPS", "1")
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{name}: {err}{}", String::from_utf8_lossy(&out.stdout));
    let counts: Vec<u64> = err.lines().filter_map(|l| l.strip_prefix("specialization: ")?.strip_suffix(" steps")?.parse().ok()).collect();
    assert_eq!(counts.len(), 1, "{name}: no steps counted in\n{err}");
    counts[0]
}

/// What a recursion `n` and `4 n` deep adds to the steps: at most six times
/// as much for four times the copies (quadratic work takes sixteen).
#[test]
fn unrolling_a_deep_recursion_takes_linear_work() {
    let n = 500;
    let dir = std::env::temp_dir().join(format!("checkers-spec-scaling-{}", std::process::id()));
    let std_cache = dir.join("std-cache");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&std_cache).unwrap();
    // The standard library's checks are run once, so the builds below do
    // the same work for it.
    steps(&dir, &std_cache, "first", &walk(0));
    let none = steps(&dir, &std_cache, "none", &walk(0));
    let small = steps(&dir, &std_cache, "small", &walk(n)) - none;
    let large = steps(&dir, &std_cache, "large", &walk(4 * n)) - none;
    let _ = std::fs::remove_dir_all(&dir);
    assert!(small >= n as u64, "a recursion {n} deep took {small} steps: no copies made?");
    assert!(large <= 6 * small, "a recursion {n} deep took {small} steps, {} deep took {large}", 4 * n);
}
