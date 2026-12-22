module action_values

# A call returning an action is a function of its arguments, as every call
# is: the same call written twice is the same action. What running one gives
# is a value of its own, bound by `<-`, known by what the action's type says.

import std.io (Io)
import std.files (IoError)
import std.terminal
import std.terminal (Term)
import std.cown
import std.cown (Cown, Sched)

fn need x y -> r : x~a, y~a, x == y, r~Unit
    ()

# Two lines read are two values: not known to be equal.
fn read_twice term -> r : term~Term, r~Io Unit
    do
        a <- terminal.read_line term
        b <- terminal.read_line term
        pure (need a b)

# The action of reading a line, written twice, is one action.
fn same_action term -> r : term~Term, r~Unit
    need (terminal.read_line term) (terminal.read_line term)

fn same_new sched -> r : sched~Sched, r~Unit
    need (cown.new 0 sched) (cown.new 0 sched)

# One result is itself.
fn once term -> r : term~Term, r~Io Unit
    do
        a <- terminal.read_line term
        pure (need a a)

# Through a closure, the same.
fn closure term -> r : term~Term, r~Unit
    let g = \_ -> terminal.read_line term
    need (g ()) (g ())

# An action's result has its refined type.
fn counted term -> r : term~Term, r~Io (n~Nat, n >= 3)
    pure 3

fn promised term -> r : term~Term, r~Io Unit
    do
        n <- counted term
        have n >= 3
        pure ()
