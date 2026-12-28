module generic_call_twice

# A function parameter called twice with the same argument gives the same
# value, whatever the caller passes: given `terminal.read_line`, the value
# is the action of reading a line, and the two are one action. Reading two
# lines is running it twice, and what each run gives is a value of its own.

import std.io (Io)
import std.terminal
import std.terminal (Term)

fn need x y -> r : x~a, y~a, x == y, r~Unit
    ()

fn both f x -> r : f~(a -> b), x~a, r~Unit
    need (f x) (f x)

fn go term -> r : term~Term, r~Unit
    both terminal.read_line term

# A program's own type of actions: `run mx` is one value however often it
# is written.
record Act a
    step~(Unit -> a)

fn run mx -> r : mx~Act a, r~a
    mx.step ()

fn same mx -> r : mx~Act Nat, r~Unit
    need (run mx) (run mx)
