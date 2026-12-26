//! An integer past a word that is only an intermediate value of integer
//! operations, whose bounds hold it within 128 bits, stays in registers
//! (SPEC §14): `(h * c + d) % p` with 61-bit operands gives its objects
//! no memory, however many times it runs.
//!
//! The work is measured as the bytes of memory the program's objects are
//! given (`CHECKERS_ALLOCATED=1`), not as time: it is exact and the same in
//! every run. A program running the operation four times as often gives
//! its objects exactly as much memory.

use std::path::Path;
use std::process::Command;

/// Below 2^61: a 61-bit number.
const P: &str = "2305843009213693951";

const PART: &str = "n~Nat, n < 2305843009213693951";

const SIGNED: &str = "n~Int, -2305843009213693951 < n, n < 2305843009213693951";

/// A program calling `step` on `n` numbers below `P` (through `blackbox`,
/// so the calls run when the program does), `step` being `body` of `h` of
/// type `arg` with result type `ty`, and adding up each result's `use_`.
fn program(arg: &str, ty: &str, body: &str, use_: &str, n: usize) -> String {
    format!(
        "module wide

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

type Arg = {arg}

fn step h -> r : h~Arg, r~{ty}
    {body}

fn many k -> r : k~Nat, r~Int
    if k == 0 then 0 else {use_} + many (k - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (many (blackbox {n}))) sys.term
        pure Success
"
    )
}

struct Case {
    name: &'static str,
    /// `h`'s type: `0 <= h < P` (`PART`) or `-P < h < P` (`SIGNED`).
    arg: &'static str,
    ty: &'static str,
    body: &'static str,
    /// Each result as a small integer, `$r` the call.
    use_: &'static str,
}

/// The bytes of memory the program for `n` calls gives its objects.
fn allocated(dir: &Path, case: &Case, n: usize) -> u64 {
    let name = format!("{}{n}", case.name);
    // Below zero too for a signed `h`: from `-(P - 1) / 2` to `(P - 1) / 2`.
    let h = if case.arg == SIGNED { format!("(k % {P} + (-1152921504606846975))") } else { format!("(k % {P})") };
    let call = format!("(step {h})");
    std::fs::write(dir.join(format!("{name}.ck")), program(case.arg, case.ty, case.body, &case.use_.replace("$r", &call), n)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", &name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(&name)).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{name}: {err}");
    err.lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap()
}

#[test]
fn intermediates_past_a_word_are_not_allocated() {
    let cases = [
        // Multiplication and addition past a word, a remainder within one.
        Case { name: "mulmod", arg: PART, ty: "Nat", body: "(h * 1609587929392839161 + 1442695040888963407) % 2305843009213693951", use_: "$r % 2" },
        // Below zero on the way: subtraction and negation.
        Case { name: "submod", arg: SIGNED, ty: "Int", body: "(h * 1609587929392839161 - 1442695040888963407) % 2305843009213693951", use_: "$r % 2" },
        Case { name: "negmod", arg: SIGNED, ty: "Int", body: "-(h * 1609587929392839161) % 2305843009213693951", use_: "$r % 2" },
        // A quotient within a word.
        Case { name: "div", arg: PART, ty: "Nat", body: "h * 1609587929392839161 / 2305843009213693951", use_: "$r % 2" },
        // A comparison.
        Case { name: "cmp", arg: SIGNED, ty: "Bool", body: "h * 1609587929392839161 > 1442695040888963407 * 1000000000", use_: "(if $r then 1 else 0)" },
        // Two steps, each past a word.
        Case {
            name: "twice",
            arg: PART,
            ty: "Nat",
            body: "(((h * 1609587929392839161 + 1442695040888963407) % 2305843009213693951) * 1609587929392839161) % 2305843009213693951",
            use_: "$r % 2",
        },
    ];
    let dir = std::env::temp_dir().join(format!("checkers-wide-work-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for case in &cases {
        let (small, large) = (allocated(&dir, case, 1000), allocated(&dir, case, 4000));
        assert_eq!(small, large, "{}: {small} bytes for 1000 calls, {large} for 4000: the intermediate values were allocated", case.name);
    }
    let _ = std::fs::remove_dir_all(&dir);
}
