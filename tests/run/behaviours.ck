module behaviours

# Behaviours run after `main`'s action has scheduled them, in the order they
# were scheduled (#534).

import std.system (System, ExitCode, Success, Failure)
import std.io (Io)
import std.cown
import std.cown (Cown, Sched)
import std.future
import std.future (Future)
import std.terminal
import std.terminal (Term)
import std.string (debug)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term, sched } = sys
        counter <- cown.new 0 sched
        when n = counter using sched
            do
                terminal.print_line ("first sees " ++ debug n) term
                pure (n + 1)
        when n = counter using sched
            do
                terminal.print_line ("second sees " ++ debug n) term
                when m = counter using sched
                    do
                        terminal.print_line ("nested sees " ++ debug m) term
                        pure (m * 10)
                pure (n + 1)
        terminal.print_line "main returns" term
        a <- future.fork sched (pure 20)
        b <- future.fork sched (pure 22)
        sum <- future.fork sched $ do
            (x, y) <- future.join (a, b)
            pure (x + y)
        # `main` gives the exit code a behaviour computes by joining its future.
        exit <- future.fork sched $ do
            s <- future.join sum
            terminal.print_line ("sum " ++ debug s) term
            pure (if s == 42 then Failure 42 else Success)
        future.join exit
