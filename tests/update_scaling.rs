//! An array in a record taken apart and rebuilt with the array updated
//! (`array.set`) is updated in place when nothing else refers to the record
//! (SPEC §14): `n` updates of an array of `n` elements take memory in
//! proportion to `n`, not `n * n`, whether the record's fields are taken by
//! `match` or by name and whether or not the function builds a value its
//! cell could be reused for.
//!
//! The work is measured as the bytes of memory the program's objects are
//! given (`CHECKERS_ALLOCATED=1`), as in `tests/tailrec_scaling.rs`: an
//! update that copies the array shows as quadratic memory.

use std::path::Path;
use std::process::Command;

/// A program making `n` updates, each by `step`, of a table of `n` slots.
/// The count goes through `blackbox`, so the updates are made when the
/// program runs, not when it is compiled.
fn program(step: &str, n: usize) -> String {
    format!(
        "module update

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.collection.array
import std.string (debug)
import std.hint (blackbox)

record Table
    slots~Array Nat
    seen~List Nat
    count~Nat

{step}

fn walk t i -> r : t~Table, i~Nat, r~Table
    decreasing i
    if i == 0
        t
    else
        let (u, _) = step t i
        walk u (i - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = blackbox {n}
        terminal.print_line (debug (walk (Table (array.repeat n 0) [] 0) n).count) sys.term
        pure Success
"
    )
}

/// The bytes of memory the program for `n` updates gives its objects.
fn allocated(dir: &Path, name: &str, step: &str, n: usize) -> u64 {
    let name = format!("{name}{n}");
    std::fs::write(dir.join(format!("{name}.ck")), program(step, n)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", &name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(&name)).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let (shown, err) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(shown.trim(), n.to_string(), "{name}: {err}");
    err.lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap()
}

/// Four times the updates of four times the slots may take at most eight
/// times the memory: copying the array at each update takes sixteen times.
fn assert_linear(name: &str, step: &str) {
    let dir = std::env::temp_dir().join(format!("checkers-update-scaling-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let small = 1000;
    let a_small = allocated(&dir, name, step, small);
    let a_large = allocated(&dir, name, step, 4 * small);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(a_large < 8 * a_small, "{name}: {small} updates allocated {a_small} bytes, {} allocated {a_large}", 4 * small);
}

/// Taken apart by `match`; nothing built has the record's three fields.
#[test]
fn by_match() {
    let step = "fn step t i -> r : t~Table, i~Nat, r~(Table, Nat)
    match t
        Table slots seen count ->
            if len slots == 0
                (Table slots seen count, 0)
            else
                let k = i % len slots
                (Table (array.set slots k (slots[k] + i)) (i :: seen) (count + 1), count)";
    assert_linear("by_match", step);
}

/// Taken apart by its fields' names.
#[test]
fn by_field() {
    let step = "fn step t i -> r : t~Table, i~Nat, r~(Table, Nat)
    if len t.slots == 0
        (t, 0)
    else
        let k = i % len t.slots
        (Table (array.set t.slots k (t.slots[k] + i)) (i :: t.seen) (t.count + 1), t.count)";
    assert_linear("by_field", step);
}
