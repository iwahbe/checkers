//! The weaker query with every definition uninterpreted (SPEC §7.2 (a))
//! leaves out the quantified facts, as the others do: where its goal needs
//! a definition's body, Z3 answers `sat` at once rather than search until
//! its limit, small and then larger, and the next queries decide.

use std::process::Command;

/// A string's rest after its first character has fewer bytes: the goal
/// needs `Seq String.uncons`'s body, and the query has what a string's
/// length in characters is (a quantified fact of `String`'s membership).
const SOURCE: &str = "module rest

export fn shorter s -> r : s~String, r~Bool, r
    match s
        []        -> True
        _ :: rest -> len rest.bytes < len s.bytes
";

/// Each query checking `SOURCE` asked: Z3's answer, the work limit and the
/// work it used. The standard library's are kept in `std_cache` (proved by
/// an earlier run).
fn queries(dir: &std::path::Path, std_cache: &std::path::Path) -> Vec<(String, u64, u64)> {
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["check", "--no-cache", "rest.ck"])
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
            let limit = l.split(" rlimit ").nth(1)?.split_whitespace().next()?.parse().ok()?;
            let used = l.split(" used ").nth(1)?.split_whitespace().next()?.parse().ok()?;
            Some((said, limit, used))
        })
        .collect()
}

#[test]
fn a_goal_needing_a_body_costs_the_uninterpreted_query_little() {
    let dir = std::env::temp_dir().join(format!("checkers-uninterpreted-work-{}", std::process::id()));
    let std_cache = dir.join("std-cache");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&std_cache).unwrap();
    std::fs::write(dir.join("rest.ck"), SOURCE).unwrap();
    // The standard library proved once, so the run below asks only the
    // program's queries.
    queries(&dir, &std_cache);
    let asked = queries(&dir, &std_cache);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(asked.iter().any(|(a, _, _)| a == "unsat"), "nothing proved: {asked:?}");
    // The weaker queries are asked with the small limit (200 000), and
    // again with the larger one (1 000 000) only where Z3 gave up: each
    // answers here, the uninterpreted one too.
    let again: Vec<&(String, u64, u64)> = asked.iter().filter(|(_, limit, _)| *limit == 1_000_000).collect();
    assert!(again.is_empty(), "Z3 gave up on a weaker query with the small limit: {again:?}, of {asked:?}");
}
