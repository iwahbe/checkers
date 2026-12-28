module par_actions

# `par`'s components are evaluated in parallel, and every function is pure:
# given a function that makes actions, `par (f (), f ())` makes two actions
# and runs neither. Each runs when a `do` block's line runs it, in order.

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.terminal
import std.terminal (Term)

fn both f -> p : f~(Unit -> Io Nat), p~(Io Nat, Io Nat)
    par (f (), f ())

fn say s term -> n : s~String, term~Term, n~Io Nat
    do
        terminal.print_line s term
        pure 1

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let term = sys.term
    let (a, b) = both (\_ -> say "x" term)
    do
        terminal.print_line "built" term
        x <- a
        terminal.print_line "between" term
        y <- b
        pure (if x + y == 2 then Success else Failure 1)
