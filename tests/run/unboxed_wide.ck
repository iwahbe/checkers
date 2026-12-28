module unboxed_wide

# Results returned as their parts (§14), six to eight words wide: as many
# as some machines return in registers, and more than others do. Each is
# taken apart by its two callers (a function called from one place is put
# there); where the machine returns fewer words, the result is a value.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string (debug)
import std.hint (blackbox)

fn six n -> r : n~Int, r~(Int, Int, Int, Int, Int, Int)
    (n, n + 1, n + 2, n + 3, n + 4, n + 5)

fn seven n -> r : n~Int, r~(Int, Int, Int, Int, Int, Int, Int)
    (n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6)

fn eight n -> r : n~Int, r~(Int, Int, Int, Int, Int, Int, Int, Int)
    (n, n + 1, n + 2, n + 3, n + 4, n + 5, n + 6, n + 7)

fn by_six n -> r : n~Int, r~Int
    let (a, b, c, d, e, f) = six n
    a + b * 10 + c * 100 + d * 1000 + e * 10000 + f * 100000

fn by_seven n -> r : n~Int, r~Int
    let (a, b, c, d, e, f, g) = seven n
    a + b + c + d + e + f + g * 1000

fn by_eight n -> r : n~Int, r~Int
    let (a, b, c, d, e, f, g, h) = eight n
    a + b + c + d + e + f + g + h * 1000

fn last_six n -> r : n~Int, r~Int
    let (_, _, _, _, _, f) = six n
    f

fn last_seven n -> r : n~Int, r~Int
    let (_, _, _, _, _, _, g) = seven n
    g

fn last_eight n -> r : n~Int, r~Int
    let (_, _, _, _, _, _, _, h) = eight n
    h

fn line s term : s~String, term~Term
    terminal.print_line s term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let term = sys.term
        # Given through `blackbox`, or the calls would be computed when compiling.
        line (debug (by_six (blackbox 1))) term
        line (debug (by_seven (blackbox 1))) term
        line (debug (by_eight (blackbox 1))) term
        line (debug (last_six (blackbox 1))) term
        line (debug (last_seven (blackbox 1))) term
        line (debug (last_eight (blackbox 1))) term
        pure Success
