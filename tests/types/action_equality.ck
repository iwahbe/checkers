module action_equality

# `==` never compares actions where the program runs, as for functions: two
# actions equal to the prover may be different closures. Through a type
# parameter too. Inside a specification, it is the prover's `==`.

import std.io (Io)
import std.terminal
import std.terminal (Term)

fn same term -> r : term~Term, r~Bool
    terminal.read_line term == terminal.read_line term

fn eq x y -> r : Eq a, x~a, y~a, r~Bool
    x == y

fn through term -> r : term~Term, r~Bool
    eq (terminal.read_line term) (terminal.read_line term)

fn proved term -> r : term~Term, r~Unit, terminal.read_line term == terminal.read_line term
    ()

fn inside term -> r : term~Term, r~Bool
    (True, terminal.print_line "" term) == (True, terminal.print_line "" term)
