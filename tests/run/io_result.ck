# Actions that may fail: an `IoResult` built from an action (`io.lift`) and
# a `Result` (`io.from`), stopped by an error (`io.fail`), whose error
# `io.catch` handles.
module io_result

import std.system (System, ExitCode, Success, Failure)
import std.io (Io, IoResult)
import std.io
import std.char
import std.string (format)
import std.terminal (Term)
import std.terminal

enum Problem
    NoInput
    NotANumber

# The number `b` writes in decimal, if it is one.
fn number b -> r : b~Bytes, r~Result Problem Nat
    if len b == 0 then Err NotANumber else digits b 0 0

fn digits b i n -> r : b~Bytes, i~Nat, i <= len b, n~Nat, r~Result Problem Nat
    decreasing len b - i
    if i == len b
        Ok n
    else if char.is_digit b[i]
        digits b (i + 1) (n * 10 + (b[i] - '0'))
    else
        Err NotANumber

fn read_number term -> n : term~Term, n~IoResult Problem Nat
    do
        line <- io.lift (terminal.read_line term)
        match line
            Ok (Some l) -> io.from (number l)
            _           -> io.fail NoInput

fn twice term -> r : term~Term, r~IoResult Problem ExitCode
    do
        n <- fmap (\n -> 2 * n) (read_number term)
        io.lift (terminal.print_line format"twice: {n}" term)
        pure Success

fn failed term e -> r : term~Term, e~Problem, r~Io ExitCode
    do
        match e
            NoInput    -> terminal.print_line "no input" term
            NotANumber -> terminal.print_line "not a number" term
        pure (Failure 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line "a number:" sys.term
        io.catch (twice sys.term) (failed sys.term)
