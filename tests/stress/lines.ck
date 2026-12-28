module lines

# 40 behaviours on 40 different cowns each print one long line. They may
# come in any order, but a `terminal` call is atomic (#559): no line is ever
# split by another.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown
import std.cown (Cown, Sched)
import std.terminal
import std.terminal (Term)
import std.string (debug)

fn rep k s -> r : k~Nat, s~String, r~String
    decreasing k
    if k == 0
        ""
    else
        s ++ rep (k - 1) s

fn shout term sched k -> u : term~Term, sched~Sched, k~Nat, u~Io Unit
    decreasing k
    if k == 0
        pure ()
    else
        do
            c <- cown.new k sched
            when n = c using sched
                do
                    terminal.print_line ("line " ++ debug n ++ " " ++ rep 200 "ab") term
                    pure n
            shout term sched (k - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        shout term sched 40
        pure Success
