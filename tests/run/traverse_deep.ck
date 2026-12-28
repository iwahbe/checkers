# `traverse` over a million elements runs in constant stack at `Option`,
# `Result e`, `List`, `Io` and `IoResult e`.
module traverse_deep

import std.system (System, ExitCode, Success)
import std.io (Io, IoResult)
import std.io
import std.terminal
import std.string (debug)
import std.hint

fn upto n acc -> r : n~Nat, acc~List Int, r~List Int
    if n == 0
        acc
    else
        upto (n - 1) (n :: acc)

fn sum xs t -> r : xs~List Int, t~Int, r~Int
    match xs
        []        -> t
        x :: rest -> sum rest (t + x)

fn total r -> s : r~Option (List Int), s~String
    match r
        Some ys -> "Some " ++ debug (sum ys 0)
        None    -> "None"

fn last_err r -> s : r~Result Int (List Int), s~String
    match r
        Ok ys -> "Ok " ++ debug (sum ys 0)
        Err x -> "Err " ++ debug x

fn twice x -> r : x~Int, r~IoResult String Int
    pure (x * 2)

fn ok_total r -> s : r~Result String (List Int), s~String
    match r
        Ok ys -> "Ok " ++ debug (sum ys 0)
        Err e -> e

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = hint.blackbox 1000000
        let xs = upto n []
        terminal.print_line (total (traverse (\x -> Some x) xs)) term
        terminal.print_line (last_err (traverse (\x -> if x == n then Err x else Ok x) xs)) term
        terminal.print_line (debug (Seq.len (traverse (\x -> [x]) xs))) term
        ys <- traverse (\x -> pure (x * 2)) xs
        terminal.print_line (debug (sum ys 0)) term
        r <- (traverse twice xs).run
        terminal.print_line (ok_total r) term
        pure Success
