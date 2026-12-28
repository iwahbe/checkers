module monadic_bind

# Actions chained by a `bind` written in the program compile to the code of
# the same steps written one after the other: no closure is built and none
# is called for a `bind`, whether its continuation is a lambda, a function
# given some of its arguments, or a function of actions; and `walk`, binding
# once per step, is a loop, running a million steps in constant stack.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

# An action: a function of `()`, stored as its one field. (`main` names
# `Applicative.pure`: this module's `pure` is `Act`'s.)
record Act a
    run~(Unit -> a)

fn pure x -> m : x~a, m~Act a
    Act (\_ -> x)

fn bind m k -> r : m~Act a, k~(a -> Act b), r~Act b
    Act (\u -> (k (m.run u)).run u)

# An action computed when the program runs, not when it is compiled.
fn step n -> m : n~Int, m~Act Int
    Act (\_ -> blackbox n + 1)

fn by_lambdas s -> m : s~Int, m~Act Int
    bind (step s) (\a -> bind (step a) (\b -> pure (a + b)))

fn add a b -> m : a~Int, b~Int, m~Act Int
    pure (a + b)

fn step_add a -> m : a~Int, m~Act Int
    bind (step a) (add a)

fn by_names s -> m : s~Int, m~Act Int
    bind (step s) step_add

fn by_actions s -> m : s~Int, m~Act Int
    bind (by_lambdas s) by_names

fn walk n acc -> m : n~Nat, acc~Int, m~Act Int
    decreasing n
    if n == 0 then pure acc else bind (step acc) (\x -> walk (n - 1) x)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let s = blackbox 1
        terminal.print_line (debug ((by_lambdas s).run ())) sys.term
        terminal.print_line (debug ((by_names s).run ())) sys.term
        terminal.print_line (debug ((by_actions s).run ())) sys.term
        terminal.print_line (debug ((walk (blackbox 1000000) 0).run ())) sys.term
        Applicative.pure Success
