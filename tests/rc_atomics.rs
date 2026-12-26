//! Reference counting's atomic operations (SPEC §14, *Memory*): code that
//! works with static data or with values no one else holds makes none.
//! Writing a number a digit at a time, each digit the shared string of its
//! character, updates no count per digit: static data's count is never
//! changed, and dropping the string being built, the only reference, is no
//! atomic operation. Walking a list no one else holds updates no count per
//! cell: the fields a `match` arm duplicates and the cell's drop are one
//! step (drop specialization), its references becoming the fields'.
//! Mapping a list no one else holds, made tail recursive modulo cons
//! (`f.dps`), updates no count per cell either: the cell being filled is
//! held only by its destination field, never counted up and down.
//!
//! Counted, not timed (`CHECKERS_RC_ATOMICS=1`): the count is exact and the
//! same in every run on one thread. Each program runs at two sizes; the
//! difference is what the larger one's work adds.

use std::path::Path;
use std::process::Command;

/// A program printing `call`'s value, its size given through `blackbox`.
fn program(name: &str, body: &str, call: &str) -> String {
    format!(
        "module {name}

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug, from_char)
import std.hint (blackbox)

{body}
export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug ({call})) sys.term
        pure Success
"
    )
}

const DIGITS: &str = "# `n` in decimal: the string of each digit's character, appended.
fn decimal n -> s : n~Nat, s~String
    decreasing n
    if n < 10 then from_char ('0' + n) else decimal (n / 10) ++ from_char ('0' + n % 10)

# The total length of the numbers from `k` down to 1, written.
fn lengths k acc -> n : k~Nat, acc~Nat, n~Nat
    decreasing k
    if k == 0 then acc else lengths (k - 1) (acc + len (decimal k).bytes)
";

const WALK: &str = "fn numbers n acc -> r : n~Nat, acc~List Int, r~List Int
    decreasing n
    if n == 0 then acc else numbers (n - 1) (n :: acc)

fn total xs acc -> s : xs~List Int, acc~Int, s~Int
    match xs
        []        -> acc
        x :: rest -> total rest (acc + x)
";

const MAP: &str = "fn bump xs -> r : xs~List Int, r~List Int
    match xs
        []        -> []
        x :: rest -> x + 1 :: bump rest
";

/// The atomic count updates running `name` made, and what it printed.
fn atomics(dir: &Path, name: &str, body: &str, call: &str) -> (u64, String) {
    let file = format!("{name}.ck");
    std::fs::write(dir.join(&file), program(name, body, call)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "--no-cache", &file, "-o", name])
        .current_dir(dir)
        .env("CHECKERS_RC_ATOMICS", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(name)).env("CHECKERS_RC_ATOMICS", "1").env("CHECKERS_THREADS", "1").output().expect("run the program");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{err}");
    let n = err
        .lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" atomic count updates"))
        .unwrap_or_else(|| panic!("no count in\n{err}"));
    (n.parse().unwrap(), String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The atomic count updates the second size adds to the first's.
fn added(name: &str, body: &str, call: impl Fn(usize) -> String, outputs: [&str; 2]) -> u64 {
    let dir = std::env::temp_dir().join(format!("checkers-rc-atomics-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (small, out_small) = atomics(&dir, name, body, &call(1000));
    let (large, out_large) = atomics(&dir, name, body, &call(2000));
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!([out_small.trim(), out_large.trim()], outputs);
    large.saturating_sub(small)
}

#[test]
fn digits_of_shared_strings_update_no_count() {
    let n = added("digits", DIGITS, |k| format!("lengths (blackbox {k}) 0"), ["2893", "6893"]);
    // 4000 more digits.
    assert_eq!(n, 0, "{n} more atomic count updates for 4000 more digits");
}

#[test]
fn walking_a_list_no_one_else_holds_updates_no_count() {
    let n = added("walk", WALK, |k| format!("total (numbers (blackbox {k}) []) 0"), ["500500", "2001000"]);
    // 1000 more cells.
    assert_eq!(n, 0, "{n} more atomic count updates for 1000 more cells");
}

#[test]
fn mapping_a_list_no_one_else_holds_updates_no_count() {
    let body = format!("{MAP}\n{WALK}");
    let n = added("map", &body, |k| format!("total (bump (numbers (blackbox {k}) [])) 0"), ["501500", "2003000"]);
    // 1000 more cells.
    assert_eq!(n, 0, "{n} more atomic count updates for 1000 more cells");
}
