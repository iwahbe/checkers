# `++` on a string or array no one else holds appends in place (§14): the
# results are those of a copy. A value still used after `++`, or one shared
# with another variable, keeps its elements.
module append_in_place

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.array
import std.collection.list
import std.string (debug)

fn line s term : s~String, term~Term
    terminal.print_line s term

# `n` digits, the first appended to `"<"`.
fn grow n -> s : n~Nat, s~String
    decreasing n
    if n == 0 then "<" else grow (n - 1) ++ debug (n % 10)

fn grow_array n -> a : n~Nat, a~Array String
    decreasing n
    if n == 0 then array.from ["<"] else grow_array (n - 1) ++ array.from [debug n]

fn grow_bytes n -> a : n~Nat, a~Array Int, len a == n + 1
    decreasing n
    if n == 0 then array.from [0] else grow_bytes (n - 1) ++ array.from [n]

fn twice s -> r : s~String, r~String
    s ++ s

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        let s = grow 20
        line s term
        # `s` is used again: the first `++` copies, the second may append.
        let t = s ++ "!"
        let u = s ++ "?"
        line (t ++ " " ++ u) term
        let shared = grow 3
        let other = shared
        let v = shared ++ "x"
        line (other ++ " " ++ v) term
        line (twice (grow 4)) term
        let a = grow_array 12
        line (debug (list.from a)) term
        let b = grow_bytes 9
        let c = drop 7 b ++ array.from [300]
        line (debug (list.from b) ++ " " ++ debug (list.from c)) term
        pure Success
