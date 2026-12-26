//! Specialization grows code only where known values make it pay: a
//! development build doesn't unroll recursion on known values (SPEC §8.9
//! *Unrolling*), however the recursion is reached. Three functions calling
//! each other in a cycle, each passing on an accumulator that grows by a
//! known value (`2 :: out`), get one copy each for the values `main` puts
//! in, not a new copy at every step of the cycle up to the depth limit (as
//! `std.markdown`'s `render_blocks`, `render_block` and `render_items`
//! did, which made `tools/checkers.ck` twice its size). Measured in
//! functions compiled and Cranelift instructions (`CHECKERS_CODE_SIZE`),
//! not time.
//!
//! A lambda known when compiling has the values it captured put in, though
//! its code leads to itself with others, unless they grow (*Lambdas in
//! their own code*).

use std::process::Command;

const CYCLE: &str = "module cycle

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string
import std.hint (blackbox)

enum Block
    Para n   : n~Nat
    Quote bs : bs~List Block
    Items is : is~List (List Block)

fn blocks f bs out -> r : f~(Nat -> Nat), bs~List Block, out~List Nat, r~List Nat
    match bs
        b :: rest -> blocks f rest (block f b out)
        []        -> out

fn block f b out -> r : f~(Nat -> Nat), b~Block, out~List Nat, r~List Nat
    match b
        Para n   -> f n :: out
        Quote bs -> 1 :: blocks f bs (2 :: out)
        Items is -> 3 :: items f is (4 :: out)

fn items f is out -> r : f~(Nat -> Nat), is~List (List Block), out~List Nat, r~List Nat
    match is
        i :: rest -> items f rest (blocks f i (5 :: out))
        []        -> out

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let k = blackbox 3
        let bs = blackbox [Quote [Para 0], Items [[Para 1]]]
        terminal.print_line (string.display (len (blocks (\\n -> n + k) bs [])) []) term
        pure Success
";

#[test]
fn recursion_through_other_functions_is_not_unrolled_in_a_development_build() {
    let dir = std::env::temp_dir().join(format!("checkers-code-size-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("cycle.ck"), CYCLE).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", "--no-cache", "cycle.ck", "-o", "cycle"])
        .current_dir(&dir)
        .env("CHECKERS_CODE_SIZE", "1")
        .output()
        .expect("run ckc");
    let err = String::from_utf8_lossy(&built.stderr);
    assert!(built.status.success(), "{err}");
    let out = Command::new(dir.join("cycle")).output().expect("run the program");
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "7\n");
    // `code size: N name` for each function compiled.
    let sizes: Vec<(usize, &str)> = err
        .lines()
        .filter_map(|l| l.strip_prefix("code size: "))
        .map(|l| {
            let (n, name) = l.split_once(' ').expect("`N name`");
            (n.parse().expect("a number"), name)
        })
        .collect();
    assert!(!sizes.is_empty(), "no code sizes in\n{err}");
    for f in ["blocks", "block", "items"] {
        // The function itself and its copy for what `main` puts in.
        let copies: Vec<usize> = sizes.iter().filter(|(_, name)| *name == f).map(|(n, _)| *n).collect();
        assert!(copies.len() <= 2, "`{f}` compiled {} times: {copies:?}", copies.len());
    }
    // Before, 265 copies of the three, of 8 927 instructions.
    let cycle: usize = sizes.iter().filter(|(_, name)| ["blocks", "block", "items"].contains(name)).map(|(n, _)| n).sum();
    assert!(cycle < 2_000, "{cycle} instructions in `blocks`, `block` and `items`");
}

/// `from`'s lambda leads to itself with one value larger and the other
/// smaller, `FUEL` times, then to none.
const LAMBDAS: &str = "module lambdas

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string
import std.hint (blackbox)

enum Gen
    End
    Gen value next : value~Int, next~(Int -> Gen)

fn from n fuel -> g : n~Int, fuel~Nat, g~Gen
    decreasing fuel
    if fuel == 0 then End else Gen n (\\k -> if k > 5 then End else from (n + 1) (fuel - 1))

partial fn walk k g -> n : k~Int, g~Gen, n~Int
    match g
        End        -> -1
        Gen v next -> if k == 0 then v else walk (k - 1) (next k)

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (string.debug (walk (blackbox 3) (from 7 FUEL))) sys.term
        pure Success
";

#[test]
fn a_known_lambda_that_leads_to_itself_with_other_values_has_them_put_in() {
    let dir = std::env::temp_dir().join(format!("checkers-known-lambdas-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // How many functions the program has.
    let functions = |fuel: usize| {
        std::fs::write(dir.join("lambdas.ck"), LAMBDAS.replace("FUEL", &fuel.to_string())).unwrap();
        let built = Command::new(env!("CARGO_BIN_EXE_ckc"))
            .args(["build", "--no-cache", "lambdas.ck", "-o", "lambdas"])
            .current_dir(&dir)
            .env("CHECKERS_COMPILED", "1")
            .output()
            .expect("run ckc");
        let err = String::from_utf8_lossy(&built.stderr).to_string();
        assert!(built.status.success(), "{err}");
        let out = Command::new(dir.join("lambdas")).output().expect("run the program");
        assert_eq!(String::from_utf8_lossy(&out.stdout), "10\n");
        let (_, all) = err.lines().find_map(|l| l.strip_prefix("functions compiled: ")?.split_once(" of ")).expect("how many functions");
        all.parse::<usize>().expect("a number")
    };
    let (few, many) = (functions(10), functions(30));
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(many - few, 20, "{few} functions, then {many}");
}
