module proof_erased

# A proof in a program that runs: nothing of the lemma or its arguments is
# evaluated, and `debug` shows it as `<proof>`.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.collection.list

lemma zero n : n~Nat
    ensures n + 0 == n

partial fn spin n -> r : n~Nat, r~Nat
    spin n

fn count n -> r : n~Nat, r~Nat
    let p = zero n
    let f = zero
    len [p, f (n + 1)]

partial fn forever n -> r : n~Nat, r~Nat
    len [zero (spin n)]

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let System { term } = sys
        let n = len args
        terminal.print_line (debug (count n, forever n)) term
        terminal.print_line (debug (zero n)) term
        terminal.print_line (debug (1, Some (zero n), zero)) term
        terminal.print_line (debug (list.map zero [n, n + 1])) term
        pure Success
