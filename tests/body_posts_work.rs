//! Where a goal needs the postconditions of calls in reflected bodies,
//! which are given last (SPEC §7.2), the query with them decides before
//! the query without them is asked with the full work limit: Z3 would
//! search that one until the limit, where the full query proves the goal
//! with far less.

use std::process::Command;

/// The pieces `split_at` cuts a string into are its bytes: the goal needs
/// what `split_at`'s body's calls promise of their results.
const SOURCE: &str = "module pieces

export fn whole n s -> r : n~Nat, s~String, n <= len s, r~Bool, r
    let (a, b) = Seq.split_at n s
    a.bytes ++ b.bytes == s.bytes
";

/// The full work limit (`RLIMIT` in src/verify/mod.rs).
const FULL: u64 = 6_000_000;

/// Each query checking `SOURCE` asked: Z3's answer, the work limit and the
/// work it used. The standard library's are kept in `std_cache` (proved by
/// an earlier run).
fn queries(dir: &std::path::Path, std_cache: &std::path::Path) -> Vec<(String, u64, u64)> {
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["check", "--no-cache", "pieces.ck"])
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
fn a_goal_needing_body_postconditions_costs_the_query_without_them_little() {
    let dir = std::env::temp_dir().join(format!("checkers-body-posts-work-{}", std::process::id()));
    let std_cache = dir.join("std-cache");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&std_cache).unwrap();
    std::fs::write(dir.join("pieces.ck"), SOURCE).unwrap();
    // The standard library proved once, so the run below asks only the
    // program's queries.
    queries(&dir, &std_cache);
    let asked = queries(&dir, &std_cache);
    let _ = std::fs::remove_dir_all(&dir);
    // The full query proves the goal with the full limit.
    assert!(asked.iter().any(|(a, limit, _)| a == "unsat" && *limit == FULL), "not proved with the full limit: {asked:?}");
    // No query is given up on with the full limit: the one without the
    // postconditions isn't asked with it once the full query has proved
    // the goal.
    let gave_up: Vec<&(String, u64, u64)> = asked.iter().filter(|(a, limit, _)| a == "unknown" && *limit == FULL).collect();
    assert!(gave_up.is_empty(), "Z3 gave up on a query with the full limit: {gave_up:?}, of {asked:?}");
}
