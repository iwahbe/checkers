module authority_closure

# An authority, a closure that captured one, and an action built with one
# may be used any number of times: called or run twice, passed to a
# parameter that isn't `own`, returned.

import std.io (Io)
import std.terminal
import std.terminal (Term)

fn say s term -> r : s~String, term~Term, r~Io Unit
    terminal.print_line s term

fn many f -> r : f~(Unit -> Io Unit), r~Io Unit
    do
        f ()
        f ()

fn twice term -> r : term~Term, r~Io Unit
    let g = \_ -> say "hello" term
    do
        g ()
        g ()

fn run_twice term -> r : term~Term, r~Io Unit
    let act = say "hello" term
    do
        act
        act

fn passed term -> r : term~Term, r~Io Unit
    many (\_ -> say "hello" term)

fn returned term -> k : term~Term, k~(Unit -> Io Unit)
    \_ -> say "hello" term
