//! Known values are kept across builds in `.checkers/` beside the checked
//! file (SPEC §8.9): computed once, reused while nothing they can run has
//! changed, computed again when something has.

use std::path::{Path, PathBuf};
use std::process::Command;

/// `ckc build` on `p.ck` in `dir`, with the cache on, then the program:
/// its output, and the known values the build computed rather than reused.
fn run(dir: &Path) -> (String, Vec<String>) {
    let built = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "p.ck", "-o", "p"])
        .current_dir(dir)
        .env_remove("CHECKERS_NO_CACHE")
        .env("CHECKERS_KNOWN_TRACE", "1")
        .output()
        .expect("run ckc");
    let stderr = String::from_utf8_lossy(&built.stderr).into_owned();
    assert!(built.status.success(), "{stderr}");
    let computed = stderr.lines().filter_map(|l| l.strip_prefix("known value computed: ")).map(str::to_string).collect();
    let out = Command::new(dir.join("p")).current_dir(dir).output().expect("run the program");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    (String::from_utf8_lossy(&out.stdout).into_owned(), computed)
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("checkers-known-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// A constant whose value native code computes when compiling (a list,
/// which the type checker's own evaluation doesn't give), and a function
/// it never runs.
fn program(element: &str, other: &str) -> String {
    format!(
        "module p

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn build n -> r : n~Nat, r~List Nat
    decreasing n
    if n == 0 then [] else {element} :: build (n - 1)

fn other x -> r : x~Nat, r~Nat
    {other}

let LIST = build 3

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug LIST) sys.term
        terminal.print_line (debug (other (len args))) sys.term
        pure Success
"
    )
}

#[test]
fn known_values_are_kept_across_builds() {
    let dir = scratch("kept");
    std::fs::write(dir.join("p.ck"), program("7", "x + 1")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    assert!(computed.iter().any(|c| c == "LIST"), "the first build computes `LIST`: {computed:?}");

    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    assert!(computed.is_empty(), "the next build reuses every value, but computed {computed:?}");

    // A function the value doesn't run: still reused.
    std::fs::write(dir.join("p.ck"), program("7", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n2\n");
    assert!(computed.is_empty(), "an edit elsewhere keeps it, but computed {computed:?}");

    // The function that computes it: computed again, with its new value.
    std::fs::write(dir.join("p.ck"), program("8", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[8, 8, 8]\n2\n");
    // Folding computes again only what uses the new value: `debug LIST`.
    let (folded, checker): (Vec<_>, Vec<_>) = computed.iter().partition(|c| c.ends_with(", folded"));
    assert_eq!(checker, ["LIST"], "an edit of `build` computes `LIST` again, and only it");
    assert!(folded.iter().all(|c| c.contains("`debug`")), "an edit of `build` folds again only what uses `LIST`: {folded:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A call folding computes in a function's body (not a constant), and a
/// function it never runs.
fn folding(element: &str, other: &str) -> String {
    format!(
        "module p

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)

fn build n -> r : n~Nat, r~List Nat
    decreasing n
    if n == 0 then [] else {element} :: build (n - 1)

fn other x -> r : x~Nat, r~Nat
    {other}

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (build 3)) sys.term
        terminal.print_line (debug (other (len args))) sys.term
        pure Success
"
    )
}

#[test]
fn folded_values_are_kept_across_builds() {
    let dir = scratch("folded");
    let folded = |computed: &[String]| computed.iter().filter(|c| c.ends_with(", folded")).cloned().collect::<Vec<_>>();
    std::fs::write(dir.join("p.ck"), folding("7", "x + 1")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    let first = folded(&computed);
    assert!(first.iter().any(|c| c.contains("`build`")), "the first build folds the call of `build`: {computed:?}");

    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    assert!(computed.is_empty(), "the next build reuses every value, but computed {computed:?}");

    // A function the call doesn't run: still reused.
    std::fs::write(dir.join("p.ck"), folding("7", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n2\n");
    assert!(computed.is_empty(), "an edit elsewhere keeps it, but computed {computed:?}");

    // The function it runs: computed again, with its new value, and
    // nothing else is.
    std::fs::write(dir.join("p.ck"), folding("8", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[8, 8, 8]\n2\n");
    assert_eq!(folded(&computed), first, "an edit of `build` computes again what runs it, and only that");
    assert_eq!(folded(&computed).len(), computed.len(), "an edit of `build` computes no other value: {computed:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A type the type checker's own evaluation computes from a known
/// argument, long enough to be kept (more than a thousand unfoldings),
/// and a function it never runs.
fn computed_type(base: &str, other: &str) -> String {
    let text = "a".repeat(1500);
    format!(
        "module p

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string

fn walk src i -> t : src~Bytes, i~Nat, i <= len src, t~Type
    decreasing len src - i
    if i == len src
        {base}
    else if src[i] == '{{'
        String
    else
        walk src (i + 1)

fn pick s x -> y : s~String, x~walk (string.bytes s) 0, y~walk (string.bytes s) 0
    x

fn other x -> r : x~Nat, r~Nat
    {other}

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (pick \"{text}{{\" \"kept\") sys.term
        terminal.print_line (string.debug (other (len args))) sys.term
        pure Success
"
    )
}

#[test]
fn computed_types_are_kept_across_builds() {
    let dir = scratch("types");
    let walk = |computed: &[String]| computed.iter().filter(|c| c.starts_with("walk ")).cloned().collect::<Vec<_>>();
    std::fs::write(dir.join("p.ck"), computed_type("Int", "x + 1")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "kept\n1\n");
    let first = walk(&computed);
    assert!(!first.is_empty(), "the first build computes the type: {computed:?}");

    let (out, computed) = run(&dir);
    assert_eq!(out, "kept\n1\n");
    assert!(computed.is_empty(), "the next build reuses every value, but computed {computed:?}");

    // A function the type doesn't run: still reused.
    std::fs::write(dir.join("p.ck"), computed_type("Int", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "kept\n2\n");
    assert!(computed.is_empty(), "an edit elsewhere keeps it, but computed {computed:?}");

    // The function that computes it: computed again, and nothing else is.
    std::fs::write(dir.join("p.ck"), computed_type("Nat", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "kept\n2\n");
    assert_eq!(computed, first, "an edit of `walk` computes the type again, and only it");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Calls and field reads carry their source positions, which take no part
/// in a known value's key: moving every position (a comment before the
/// module) computes nothing again, whether the type checker's, native
/// code's or folding's.
#[test]
fn moved_positions_keep_known_values() {
    let dir = scratch("moved");
    let text = |prefix: &str| format!("{prefix}{}", program("7", "x + 1"));
    std::fs::write(dir.join("p.ck"), text("")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    assert!(computed.iter().any(|c| c == "LIST"), "the first build computes `LIST`: {computed:?}");

    std::fs::write(dir.join("p.ck"), text("# Every position moves.\n\n")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    assert!(computed.is_empty(), "moved positions keep every value, but computed {computed:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A constant whose value is a lambda's closure: its code (a lambda in
/// `adder`'s body) and the value it captured. And a function it never runs.
fn closure(body: &str, other: &str) -> String {
    format!(
        "module p

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn adder n -> f : n~Int, f~(Int -> Int)
    let m = n * n
    \\x -> {body}

fn other x -> r : x~Nat, r~Nat
    {other}

let BY_TWO = adder 2

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug (BY_TWO (blackbox 3))) sys.term
        terminal.print_line (debug (other (len args))) sys.term
        pure Success
"
    )
}

#[test]
fn closures_are_kept_across_builds() {
    let dir = scratch("closure");
    std::fs::write(dir.join("p.ck"), closure("x + m", "x + 1")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "7\n1\n");
    assert!(computed.iter().any(|c| c == "BY_TWO"), "the first build computes `BY_TWO`: {computed:?}");

    let (out, computed) = run(&dir);
    assert_eq!(out, "7\n1\n");
    assert!(computed.is_empty(), "the next build reuses every value, but computed {computed:?}");

    // A function the closure doesn't run: still reused.
    std::fs::write(dir.join("p.ck"), closure("x + m", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "7\n2\n");
    assert!(computed.is_empty(), "an edit elsewhere keeps it, but computed {computed:?}");

    // The function whose lambda it is: computed again, with its new code.
    std::fs::write(dir.join("p.ck"), closure("x * m", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "12\n2\n");
    assert_eq!(computed, ["BY_TWO"], "an edit of `adder` computes `BY_TWO` again, and only it");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Calls folding computes whose values are functions: a lambda's closure
/// with the value it captured (`adder 2`), and a function given an
/// argument (`plus 2`), each `main` keeps as a value. And a function
/// neither runs.
fn folded_functions(body: &str, other: &str) -> String {
    format!(
        "module p

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn adder n -> f : n~Int, f~(Int -> Int)
    \\x -> {body}

fn plus a b -> c : a~Int, b~Int, c~Int
    a + b

fn twice f -> g : f~(Int -> Int), g~(Int -> Int)
    f

fn pick b -> f : b~Bool, f~(Int -> Int)
    if b then adder 2 else twice (plus 2)

fn other x -> r : x~Nat, r~Nat
    {other}

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let f = pick (blackbox True)
    let g = pick (blackbox False)
    do
        terminal.print_line (debug (f 3)) sys.term
        terminal.print_line (debug (g 3)) sys.term
        terminal.print_line (debug (other (len args))) sys.term
        pure Success
"
    )
}

#[test]
fn folded_functions_are_kept_across_builds() {
    let dir = scratch("folded-functions");
    let folded = |computed: &[String]| computed.iter().filter(|c| c.ends_with(", folded")).cloned().collect::<Vec<_>>();
    std::fs::write(dir.join("p.ck"), folded_functions("x + n", "x + 1")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "5\n5\n1\n");
    let first = folded(&computed);
    for f in ["`adder`", "`plus`"] {
        assert!(first.iter().any(|c| c.contains(f)), "the first build folds the call of {f}: {computed:?}");
    }

    let (out, computed) = run(&dir);
    assert_eq!(out, "5\n5\n1\n");
    assert!(computed.is_empty(), "the next build reuses every value, but computed {computed:?}");

    // A function the calls don't run: still reused.
    std::fs::write(dir.join("p.ck"), folded_functions("x + n", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "5\n5\n2\n");
    assert!(computed.is_empty(), "an edit elsewhere keeps them, but computed {computed:?}");

    // The function whose lambda it is: computed again, with its new code.
    std::fs::write(dir.join("p.ck"), folded_functions("x * n", "x + 2")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "6\n5\n2\n");
    let again = folded(&computed);
    assert!(again.len() == 1 && again[0].contains("`adder`"), "an edit of `adder` computes its call again, and only it: {computed:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A type computed by a function of the module itself, past the steps a
/// value is kept after, in a signature whose obligation needs its sort:
/// the prover computes it with the module's functions unfolding, as the
/// type checker did, so it reuses the value the type checker kept rather
/// than computing it again.
#[test]
fn the_prover_reuses_its_modules_computed_types() {
    let dir = scratch("prover");
    let text = "module p

fn deep n -> r : n~Nat, r~Type
    if n == 0 then Int else deep (n - 1)

fn next x -> r : x~deep 2000, r~Int, r == x + 1
    x + 1
";
    std::fs::write(dir.join("p.ck"), text).unwrap();
    let check = || {
        let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
            .args(["check", "p.ck"])
            .current_dir(&dir)
            .env_remove("CHECKERS_NO_CACHE")
            .env("CHECKERS_KNOWN_TRACE", "1")
            .output()
            .expect("run ckc");
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{stderr}{}", String::from_utf8_lossy(&out.stdout));
        stderr.lines().filter_map(|l| l.strip_prefix("known value computed: ")).map(str::to_string).collect::<Vec<_>>()
    };
    // The standard library's modules the prelude loads compute their own
    // known values in the first build too (`len PUNCTUATION`).
    let first = check();
    assert_eq!(first.iter().filter(|v| *v == "deep 2000").count(), 1, "the first build computes the type once: {first:?}");
    assert!(check().is_empty(), "the next build reuses it");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A key's digest only finds its entry: each digest in it stands for a
/// text kept beside the values, which a build compares with its own. A
/// kept text that differs (as one that collided with the build's, kept
/// first, would) makes the build compute its values again rather than
/// reuse another key's.
#[test]
fn a_digest_is_confirmed_by_its_text() {
    let dir = scratch("confirmed");
    std::fs::write(dir.join("p.ck"), program("7", "x + 1")).unwrap();
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    assert!(computed.iter().any(|c| c == "LIST"), "the first build computes `LIST`: {computed:?}");

    let texts = dir.join(".checkers/known/texts");
    let kept: Vec<PathBuf> = std::fs::read_dir(&texts).expect("the texts of the keys are kept").map(|e| e.unwrap().path()).collect();
    assert!(!kept.is_empty(), "the texts of the keys are kept");
    for p in &kept {
        let mut text = std::fs::read(p).unwrap();
        text.push(b'\n');
        std::fs::write(p, text).unwrap();
    }
    let (out, computed) = run(&dir);
    assert_eq!(out, "[7, 7, 7]\n1\n");
    assert!(computed.iter().any(|c| c == "LIST"), "no kept text matches: `LIST` is computed again, but computed {computed:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A value shown when compiling, of type `name`, with `decls` before it:
/// declarations that can change how the value is shown.
fn shown(name: &str, decls: &str) -> String {
    let names = if decls.contains("instance Debug") { "Debug, debug" } else { "debug" };
    format!(
        "module p

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string ({names})
{decls}
record {name}
    n~Int

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug ({name} 5)) sys.term
        terminal.print_line (debug [{name} 5]) sys.term
        pure Success
"
    )
}

/// A value shown when compiling is shown by its type, which its type
/// descriptor names by the type's number in the program (a one-field
/// record is stored as its field, so the value names no constructor):
/// what is kept is computed again when the type, its number, or its
/// `Debug` changes.
#[test]
fn shown_values_follow_their_type() {
    let dir = scratch("shown");
    let build = |name: &str, decls: &str| {
        std::fs::write(dir.join("p.ck"), shown(name, decls)).unwrap();
        run(&dir).0
    };
    assert_eq!(build("Old", ""), "Old 5\n[Old 5]\n");
    let (out, computed) = run(&dir);
    assert_eq!(out, "Old 5\n[Old 5]\n");
    assert!(computed.is_empty(), "the next build reuses every value, but computed {computed:?}");
    // Renamed.
    assert_eq!(build("New", ""), "New 5\n[New 5]\n");
    // Another type numbered before it, which takes its number.
    assert_eq!(build("New", "\nrecord Old\n    n~Int\n"), "New 5\n[New 5]\n");
    assert_eq!(build("Old", "\nrecord New\n    n~Int\n"), "Old 5\n[Old 5]\n");
    // Its own `Debug`, added and edited.
    let own = |text: &str| format!("\ninstance Debug Old\n    fn debug p\n        \"{text}\"\n");
    assert_eq!(build("Old", &own("an old")), "an old\n[an old]\n");
    assert_eq!(build("Old", &own("another")), "another\n[another]\n");
    assert_eq!(build("Old", ""), "Old 5\n[Old 5]\n");
    let _ = std::fs::remove_dir_all(&dir);
}
