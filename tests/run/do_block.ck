# `do` blocks run: a `Result` stops at its first error, an `Option` at
# `None`, a `List` tries every choice, and a generic block takes the
# monad's dictionary at run time.
module do_block

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.string (debug)
import std.hint (blackbox)

fn digit c -> r : c~Int, r~Result String Int
    if c < 10 then Ok c else Err "big"

fn sum3 a b c -> r : a~Int, b~Int, c~Int, r~Result String Int
    do
        x <- digit a
        y <- digit b
        z <- digit c
        pure (x + y + z)

fn half n -> r : n~Int, r~Option Int
    if n % 2 == 0 then Some (n / 2) else None

fn eighth n -> r : n~Int, r~Option Int
    do
        a <- half n
        b <- half a
        half b

fn twice mx -> r : Monad m, mx~m Int, r~m Int
    do
        x <- mx
        y <- mx
        pure (x + y)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (debug (sum3 (blackbox 1) 2 3)) t
        terminal.print_line (debug (sum3 (blackbox 1) 20 3)) t
        terminal.print_line (debug (eighth (blackbox 16))) t
        terminal.print_line (debug (eighth (blackbox 12))) t
        terminal.print_line (debug (twice (blackbox [1, 2]))) t
        terminal.print_line (debug (twice (blackbox (digit 4)))) t
        pure Success
