module folded_lambda_shared

# A lambda's closure computed when compiling is one object, however the code
# that computed it was compiled: `pick`'s `wrap [1]` is folded in `pick`'s
# code, where `onto xs []` calls a copy of `onto` made for `[]`, and `ONE` is
# computed by itself, where it calls `onto`. Both are the same value, so
# `pick` and `by_hand` load the same objects.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn wrap n -> p : n~List Int, p~(List Int -> List Int, Int)
    (\xs -> onto xs [] ++ n, 0)

fn pick b -> p : b~Bool, p~(List Int -> List Int, Int)
    if b then wrap [1] else wrap [2]

let ONE = wrap [1]

let TWO = wrap [2]

fn by_hand b -> p : b~Bool, p~(List Int -> List Int, Int)
    if b then ONE else TWO

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let (f, _) = pick (blackbox True)
        let (g, _) = by_hand (blackbox False)
        terminal.print_line (debug (f [3, 4])) sys.term
        terminal.print_line (debug (g [3, 4])) sys.term
        pure Success

fn onto xs acc -> ys : xs~List Int, acc~List Int, ys~List Int
    match xs
        []        -> acc
        x :: rest -> onto rest (x :: acc)
