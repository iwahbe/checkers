module bind_chain

# A chain of five actions joined by `bind`, each continuation a lambda,
# compiles to the code of the same steps written one after the other: each
# continuation's copy of `bind` is called from one place only, by the copy
# before it, and is put there (§14), so the chain is one function, as the
# direct style is. Each of `by_binds` and `direct` is called from two
# places, so it stays a function of its own.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.string (debug)
import std.terminal
import std.terminal (Term)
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

fn by_binds s -> r : s~Int, r~Int
    let m = bind (step s) (\a -> bind (step a) (\b -> bind (step b) (\c -> bind (step c) (\d -> bind (step d) (\e -> pure (a + b + c + d + e))))))
    m.run ()

fn inc n -> r : n~Int, r~Int
    blackbox n + 1

fn direct s -> r : s~Int, r~Int
    let a = inc s
    let b = inc a
    let c = inc b
    let d = inc c
    let e = inc d
    a + b + c + d + e

fn line n term -> r : n~Int, term~Term, r~Io Unit
    terminal.print_line (debug n) term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        line (by_binds (blackbox 1)) sys.term
        line (by_binds (blackbox 10)) sys.term
        line (direct (blackbox 1)) sys.term
        line (direct (blackbox 10)) sys.term
        Applicative.pure Success
