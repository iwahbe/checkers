# A `do` line of another monad: the `help:` names a function that converts
# it to the block's monad, where its module or the line's has one.
module do_convert_help

import std.io
import std.io (Io, IoResult)
import std.terminal (Term)
import std.terminal

fn io_line term -> r : term~Term, r~IoResult String Unit
    do
        terminal.print_line "x" term
        pure ()

fn result_line x -> r : x~Result String Nat, r~IoResult String Nat
    do
        n <- x
        pure (n + 1)

fn last_line x -> r : x~Result String Nat, r~IoResult String Nat
    do
        _ <- pure 1
        x

# Nothing converts an `Option` to an `IoResult`.
fn option_line x -> r : x~Option Nat, r~IoResult String Nat
    do
        n <- x
        pure n
