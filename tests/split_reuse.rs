//! `split` on a list no one else refers to reuses its cells for the pieces,
//! as they are taken off (here by `list.from`)
//! (SPEC §16.3): the memory it takes beyond the list's own doesn't grow
//! with the list. On a list that is shared, the pieces are copied.
//!
//! The memory is the bytes the program's objects are given
//! (`CHECKERS_ALLOCATED=1`), exact and the same in every run.

use std::path::Path;
use std::process::Command;

/// A program making a list of `n` ones and, with `split`, cutting it at
/// its zeros (`shared`: while the program still refers to the list).
fn program(n: usize, cut: bool, shared: bool) -> String {
    let parts = match (cut, shared) {
        (false, _) => "[xs]",
        (true, false) => "list.from (split (\\x -> x == 0) xs)",
        (true, true) => "list.from (split (\\x -> x == 0) xs) ++ [xs]",
    };
    format!(
        "module reuse

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list
import std.hint (blackbox)

fn ones n -> r : n~Nat, r~List Int
    decreasing n
    if n == 0 then [] else 1 :: ones (n - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = ones (blackbox {n})
        let parts = {parts}
        terminal.print_line (debug (len parts)) sys.term
        pure Success
"
    )
}

fn allocated(dir: &Path, n: usize, cut: bool, shared: bool) -> u64 {
    let name = format!("reuse{n}{}{}", cut as u8, shared as u8);
    std::fs::write(dir.join(format!("{name}.ck")), program(n, cut, shared)).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_ckc"))
        .args(["build", &format!("{name}.ck"), "-o", &name])
        .current_dir(dir)
        .env("CHECKERS_NO_CACHE", "1")
        .output()
        .expect("run ckc");
    assert!(out.status.success(), "{name}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let out = Command::new(dir.join(&name)).env("CHECKERS_THREADS", "1").env("CHECKERS_ALLOCATED", "1").output().expect("run the program");
    let err = String::from_utf8_lossy(&out.stderr);
    err.lines()
        .find_map(|l| l.strip_prefix("checkers runtime: ")?.strip_suffix(" bytes allocated"))
        .unwrap_or_else(|| panic!("{name}: no count of bytes allocated in\n{err}"))
        .parse()
        .unwrap()
}

#[test]
fn split_reuses_an_unshared_list() {
    let dir = std::env::temp_dir().join(format!("checkers-split-reuse-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let extra = |n: usize, shared: bool| allocated(&dir, n, true, shared) - allocated(&dir, n, false, false);
    // Unshared: the same few objects whatever the list's length.
    let (small, large) = (extra(1000, false), extra(4000, false));
    // Shared: a copy of each cell.
    let (copied_small, copied_large) = (extra(1000, true), extra(4000, true));
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(small, large, "split of an unshared list takes memory growing with it: {small} bytes for 1000 elements, {large} for 4000");
    assert!(copied_large > copied_small, "split of a shared list copies it: {copied_small} bytes for 1000 elements, {copied_large} for 4000");
}
