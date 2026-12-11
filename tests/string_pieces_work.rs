//! `String`'s `split_at` promises its pieces' bytes are the string's
//! (SPEC §9.8), so a caller's goal that they are is a fact of the call:
//! the first query asked proves it with the small work limit. Proved
//! instead from the slices `string_prefix` and `string_drop` promise, Z3
//! searched a million steps or more, and found the proof or not by how
//! the standard library's symbols are spelled.

use std::process::Command;

const SOURCE: &str = "module pieces

export fn whole n s -> r : n~Nat, s~String, n <= len s, r~Bool, r
    let (a, b) = Seq.split_at n s
    a.bytes ++ b.bytes == s.bytes
";

/// The work limit each query is tried with first (`FIRST_RLIMIT` in
/// src/verify/mod.rs).
const FIRST: u64 = 200_000;

/// The work limit of the query asking whether `whole`'s conditions can all
/// hold (`VACUITY_RLIMIT`), which proves nothing.
const VACUITY: u64 = 20_000;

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
fn a_string_s_pieces_are_its_bytes_at_once() {
    let dir = std::env::temp_dir().join(format!("checkers-string-pieces-work-{}", std::process::id()));
    let std_cache = dir.join("std-cache");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&std_cache).unwrap();
    std::fs::write(dir.join("pieces.ck"), SOURCE).unwrap();
    // The standard library proved once, so the run below asks only the
    // program's queries.
    queries(&dir, &std_cache);
    let asked = queries(&dir, &std_cache);
    let _ = std::fs::remove_dir_all(&dir);
    let proofs: Vec<&(String, u64, u64)> = asked.iter().filter(|(_, limit, _)| *limit != VACUITY).collect();
    // Two obligations, `split_at`'s precondition and `whole`'s
    // postcondition: each proved by the first query, with the first limit.
    assert!(proofs.len() == 2, "more queries than the obligations: {asked:?}");
    let slow: Vec<&&(String, u64, u64)> = proofs.iter().filter(|(a, limit, _)| a != "unsat" || *limit != FIRST).collect();
    assert!(slow.is_empty(), "not proved by the first query with the first limit: {slow:?}, of {asked:?}");
}
