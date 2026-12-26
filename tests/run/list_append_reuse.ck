# A list's `++` keeps the left list's cells that no one else refers to and
# copies the rest (§14). Every list, the left one used again after `++`
# too, is what a copy would give.
module list_append_reuse

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.list
import std.string (debug)
import std.hint (blackbox)

fn line s term : s~String, term~Term
    terminal.print_line s term

# `k`, `k - 1`, …, `1` in front of `acc`, built when the program runs.
fn down k acc -> r : k~Nat, acc~List Nat, r~List Nat
    decreasing k
    if k == 0 then acc else down (k - 1) (k :: acc)

# `f (k - 1) ++ piece`, made tail recursion: each step's piece put in front.
fn pieces k -> r : k~Nat, r~List Nat
    decreasing k
    if k == 0 then down 2 [] else pieces (k - 1) ++ down 2 [k * 10]

# `piece ++ f (k - 1)`: the pieces put in front of the base case at the end.
fn after k -> r : k~Nat, r~List Nat
    decreasing k
    if k == 0 then down 2 [] else down 2 [k * 10] ++ after (k - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        let n = blackbox 3
        # No one else holds the left list: its cells are the result's.
        line (debug (list.reverse (down n []) ++ [0])) term
        # The left list used again after `++`: copied, and unchanged.
        let xs = down n []
        let ys = xs ++ [0]
        line (debug ys ++ " " ++ debug xs) term
        # Its first cells no one else's, the rest shared: those kept, the
        # rest copied.
        let front = 7 :: 8 :: xs
        let zs = front ++ [9]
        line (debug zs ++ " " ++ debug xs) term
        # The right list a part of the left one, or the left one itself.
        let ws = down n []
        let rest = match ws
            []      -> []
            _ :: tl -> tl
        line (debug (ws ++ rest) ++ " " ++ debug rest) term
        let vs = down n []
        line (debug (vs ++ vs)) term
        # An empty right list: the left list itself.
        let us = down n []
        let us2 = us ++ []
        line (debug us2 ++ " " ++ debug us) term
        # A literal's cells are shared by every run.
        line (debug ([1, 2] ++ down n [])) term
        line (debug (pieces n) ++ " " ++ debug (after n)) term
        pure Success
