//! A chain of actions joined by a `bind` written in the program compiles to
//! the code of the steps written one after the other (SPEC §14): a loop
//! binding once per step runs in constant memory, as the loop written
//! directly does, however many steps it takes, where a closure built for
//! each `bind` would take memory in proportion to the steps.
//!
//! So does a loop of `Io` actions in a `do` block: `Io`'s `bind` passes
//! the world along (SPEC §14).
//!
//! The work is measured as the bytes of memory the program's objects are
//! given (`CHECKERS_ALLOCATED=1`), not as time: it is exact and the same in
//! every run.

use std::path::Path;
use std::process::Command;

/// A program running `walk` for `n` steps, each adding one to a count, by
/// actions chained with `bind` (`monadic`) or written directly. The count
/// of steps goes through `blackbox`, so the steps are taken when the
/// program runs, not when it is compiled. `main` names `Applicative.pure`: the
/// program's own `pure` is `Act`'s.
fn program(kind: Kind, n: usize) -> String {
    let walk = if kind == Kind::Io {
        "fn walk n acc -> m : n~Nat, acc~Int, m~Io Int
    decreasing n
    if n == 0
        pure acc
    else
        do
            x <- pure (blackbox acc + 1)
            walk (n - 1) x"
    } else if kind == Kind::IoStep {
        "fn step n -> m : n~Int, m~Io Int
    pure (blackbox n + 1)

fn walk n acc -> m : n~Nat, acc~Int, m~Io Int
    decreasing n
    if n == 0
        pure acc
    else
        do
            x <- step acc
            walk (n - 1) x"
    } else if kind == Kind::IoResult {
        "fn step n -> m : n~Int, m~IoResult String Int
    pure (blackbox n + 1)

fn walk n acc -> m : n~Nat, acc~Int, m~IoResult String Int
    decreasing n
    if n == 0
        pure acc
    else
        do
            x <- step acc
            walk (n - 1) x"
    } else if kind == Kind::Act {
        "record Act a
    run~(Unit -> a)

fn pure x -> m : x~a, m~Act a
    Act (\\_ -> x)

fn bind m k -> r : m~Act a, k~(a -> Act b), r~Act b
    Act (\\u -> (k (m.run u)).run u)

fn step n -> m : n~Int, m~Act Int
    Act (\\_ -> blackbox n + 1)

fn walk n acc -> m : n~Nat, acc~Int, m~Act Int
    decreasing n
    if n == 0 then pure acc else bind (step acc) (\\x -> walk (n - 1) x)

fn run n -> r : n~Nat, r~Int
    (walk n 0).run ()"
    } else {
        "fn walk n acc -> r : n~Nat, acc~Int, r~Int
    decreasing n
    if n == 0 then acc else walk (n - 1) (blackbox acc + 1)

fn run n -> r : n~Nat, r~Int
    walk n 0"
    };
    let main = if kind == Kind::IoResult {
        format!(
            "    do
        r <- io.catch (walk (blackbox {n}) 0) (\\_ -> pure 0)
        terminal.print_line (debug r) sys.term
        pure Success"
        )
    } else if matches!(kind, Kind::Io | Kind::IoStep) {
        format!(
            "    do
        r <- walk (blackbox {n}) 0
        terminal.print_line (debug r) sys.term
        pure Success"
        )
    } else {
        format!(
            "    do
        terminal.print_line (debug (run (blackbox {n}))) sys.term
        Applicative.pure Success"
        )
    };
    format!(
        "module walk

import std.system (System, ExitCode, Success)
import std.io (Io, IoResult)
import std.io
import std.terminal
import std.string (debug)
import std.hint (blackbox)

{walk}

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
{main}
"
    )
}

/// How the loop is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    /// Directly, a function of numbers.
    Direct,
    /// With the program's own actions, `Act`, and its own `bind`.
    Act,
    /// With `Io`'s actions, in a `do` block.
    Io,
    /// With `Io`'s actions, each step an action a function gives.
    IoStep,
    IoResult,
}

/// The bytes of memory the program for `n` steps gives its objects.
fn allocated(dir: &Path, kind: Kind, n: usize) -> u64 {
    let name = format!("{kind:?}{n}").to_lowercase();
    std::fs::write(dir.join(format!("{name}.ck")), program(kind, n)).unwrap();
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

/// The loop of actions takes the memory the loop written directly takes,
/// whether it runs a thousand steps or four thousand.
#[test]
fn a_loop_of_actions_takes_no_memory_per_step() {
    let dir = std::env::temp_dir().join(format!("checkers-bind-scaling-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let direct = allocated(&dir, Kind::Direct, 1000);
    let small = allocated(&dir, Kind::Act, 1000);
    let large = allocated(&dir, Kind::Act, 4000);
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!((small, large), (direct, direct), "1000 steps allocated {small} bytes, 4000 allocated {large}; written directly, {direct}");
}

/// A loop of `Io` actions takes no memory per step either, nor one of
/// `IoResult` actions (a record of an `Io`, stored as it).
#[test]
fn a_loop_of_io_actions_takes_no_memory_per_step() {
    let dir = std::env::temp_dir().join(format!("checkers-io-bind-scaling-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for kind in [Kind::Io, Kind::IoStep, Kind::IoResult] {
        let small = allocated(&dir, kind, 1000);
        let large = allocated(&dir, kind, 4000);
        assert_eq!(small, large, "{kind:?}: 1000 steps allocated {small} bytes, 4000 allocated {large}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
