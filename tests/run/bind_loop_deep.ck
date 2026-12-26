module bind_loop_deep

# A loop of `bind`s over a monad parameter, run at `IoResult e`: each step's
# continuation calls `walk` through a closure, in tail position, so the loop
# runs in constant stack.

import std.system (System, ExitCode, Success)
import std.io (Io, IoResult)
import std.io
import std.terminal
import std.string (debug)
import std.hint

fn upto n acc -> r : n~Nat, acc~List Int, r~List Int
    if n == 0
        acc
    else
        upto (n - 1) (n :: acc)

fn walk g xs acc -> r : Monad m, g~(Int -> m Int), xs~List Int, acc~Int, r~m Int
    match xs
        []        -> pure acc
        x :: rest -> bind (g x) (\y -> walk g rest (y + acc))

fn twice x -> r : x~Int, r~IoResult String Int
    pure (x * 2)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let xs = upto (hint.blackbox 10000000) []
        r <- (walk twice xs 0).run
        terminal.print_line (debug r) sys.term
        pure Success
