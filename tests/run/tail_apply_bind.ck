# A function's value built by a recursive function and run: each step's
# call of the next is in tail position, through a partial application, so
# a million steps run in constant stack (§14).
module tail_apply_bind

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

record Step a
    run~(Unit -> a)

fn done x -> m : x~a, m~Step a
    Step (\_ -> x)

fn bind m k -> r : m~Step a, k~(a -> Step b), r~Step b
    Step (\u -> (k (m.run u)).run u)

fn count n acc -> m : n~Nat, acc~Int, m~Step Int
    decreasing n
    if n == 0 then done acc else bind (done (acc + 1)) (\x -> count (n - 1) x)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        terminal.print_line (debug ((count (blackbox 1000000) 0).run ())) sys.term
        pure Success
