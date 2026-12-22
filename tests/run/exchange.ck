module exchange

# A `when` holding two different cowns swaps their contents.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown
import std.cown (Cown, Sched)
import std.terminal
import std.terminal (Term)

fn exchange x y sched -> r : x~Cown String, y~Cown String, x != y, sched~Sched, r~Io Unit
    when a = x, b = y using sched
        pure (b, a)

fn show x y term sched -> r : x~Cown String, y~Cown String, x != y, term~Term, sched~Sched, r~Io Unit
    when a = x, b = y using sched
        do
            terminal.print_line (a ++ " " ++ b) term
            pure (a, b)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term, sched } = sys
        c <- cown.new "left" sched
        d <- cown.new "right" sched
        show c d term sched
        exchange c d sched
        show c d term sched
        pure Success
