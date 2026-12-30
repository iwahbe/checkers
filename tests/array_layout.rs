//! An array is stored by its elements' type (SPEC §14, *Arrays*): one byte
//! each where they are known when compiling to be below 256, whether the
//! bound is a literal, a constant, a call of a function whose body is hidden
//! or of one in the same module, or comes from a type equation.
//!
//! No output of a program says how an array is stored (§9.11), so the bytes
//! of memory its objects are given are measured (`CHECKERS_ALLOCATED=1`).

use std::process::Command;

const N: u64 = 100_000;

/// The bytes of memory given to a program that makes `xs`, an array of `len`
/// elements, with `n` equal to `N` and known only when it runs.
fn allocated(name: &str, xs: &str, len: u64) -> u64 {
    let dir = std::env::temp_dir().join(format!("checkers-array-layout-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let program = format!(
        "module {name}

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.collection.array
import std.hint (blackbox)
import std.math

fn sized k -> r : k~Nat, r~Nat
    count (array.repeat k 7) 7

let SIZE = sized 256

fn copies n xs -> r : Seq s, Seq.Elem s == U8, n~Nat, xs~s, r~Array (Seq.Elem s)
    match xs
        x :: _ -> array.repeat n x
        _      -> array.from []

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let n = blackbox {N}
        let xs = {xs}
        terminal.print_line (debug (len xs)) sys.term
        pure Success
"
    );
    std::fs::write(dir.join(format!("{name}.ck")), program).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", name])
        .current_dir(&dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(name)).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let (shown, err) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(shown.trim(), len.to_string(), "{name}: {err}");
    let _ = std::fs::remove_dir_all(&dir);
    err.lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap()
}

/// `xs` is stored in `each` bytes an element.
fn stored(name: &str, xs: &str, each: u64) {
    stored_len(name, xs, N, each);
}

/// `xs`, of `len` elements, is stored in `each` bytes an element, and
/// nothing else of its size is made on the way.
fn stored_len(name: &str, xs: &str, len: u64, each: u64) {
    let a = allocated(name, xs, len);
    assert!((each * len..each * len + len / 2).contains(&a), "{name}: {a} bytes for {len} elements, not {each} each");
}

/// A literal at an array is one object, with no list made on the way (§9.8).
#[test]
fn a_literal_is_made_at_once() {
    let len = 5000;
    let elements = vec!["n % 256"; len as usize].join(", ");
    stored_len("bytes_literal", &format!("the Bytes [{elements}]"), len, 1);
    stored_len("numbers_literal", &format!("the (Array Nat) (0 :: [{}])", vec!["n"; len as usize - 1].join(", ")), len, 8);
}

#[test]
fn literal_bound() {
    stored("literal", "array.init n (\\i -> i % 256)", 1);
}

#[test]
fn wider_bound() {
    stored("wider", "array.init n (\\i -> i % 257)", 2);
}

#[test]
fn no_bound() {
    stored("unbounded", "array.init n (\\i -> i)", 8);
}

#[test]
fn bound_by_std_call() {
    stored("std_call", "array.init n (\\i -> i % math.pow 2 8)", 1);
}

#[test]
fn bound_by_sealed_call() {
    stored("sealed_call", "array.init n (\\i -> if 0 < count (array.repeat 256 7) 7 then i % count (array.repeat 256 7) 7 else 0)", 1);
}

#[test]
fn bound_by_own_constant() {
    stored("own_constant", "array.init n (\\i -> if 0 < SIZE then i % SIZE else 0)", 1);
}

#[test]
fn bound_by_own_call() {
    stored("own_call", "array.init n (\\i -> if 0 < sized 256 then i % sized 256 else 0)", 1);
}

#[test]
fn by_type_equation() {
    stored("equation", "copies n b\"a\"", 1);
}
