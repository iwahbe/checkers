# A call in tail position is a tail call however its function is reached
# (§14): a partial application the call completes, a function given more
# arguments than it takes (its result takes the rest), and a partial
# application given more than it waits for. Each loop runs a million steps
# in constant stack. `blackbox` hides which function is applied.
module tail_apply

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

partial fn by_pap n acc u -> r : n~Nat, acc~Int, u~Unit, r~Int
    if n == 0 then acc else (blackbox (by_pap (n - 1) (acc + 1))) u

partial fn by_over n acc -> r : n~Nat, acc~Int, r~Int
    if n == 0 then acc else (blackbox over_next) (n - 1) (acc + 1)

partial fn over_next n -> f : n~Nat, f~(Int -> Int)
    let m = blackbox n
    by_over m

partial fn by_pap_over n acc -> r : n~Nat, acc~Int, r~Int
    if n == 0 then acc else (blackbox (pap_over_next ())) (n - 1) (acc + 1)

partial fn pap_over_next u n -> f : u~Unit, n~Nat, f~(Int -> Int)
    let m = blackbox n
    by_pap_over m

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let steps = blackbox 1000000
        terminal.print_line (debug (by_pap steps 0 ())) sys.term
        terminal.print_line (debug (by_over steps 0)) sys.term
        terminal.print_line (debug (by_pap_over steps 0)) sys.term
        pure Success
