# The capabilities a test may take are given to it confined (§17.1):
# `System`, `Proc` and `Net` can't be.
module test_capabilities

import std.system (System, Proc, Net)
import std.terminal (Term)
import std.terminal
import std.io (Io)

test everything sys -> ok : sys~System, ok~Bool, ok
    True

test processes p -> ok : p~Proc, ok~Bool, ok
    True

test network n -> ok : n~Net, ok~Bool, ok
    True

test prints t -> r : t~Term, r~Io (ok~Bool, ok)
    do
        terminal.print_line "hello" t
        pure True
