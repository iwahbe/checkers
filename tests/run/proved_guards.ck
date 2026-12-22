module proved_guards

# Guarded operations whose obligations are proved (§13.3): a `Nat`
# subtraction, a division, an index and a `when` on two cowns compile with
# no run-time check. A division by a divisor proved not zero is the same
# code as one whose bounds show it. Each function is too big to be inlined
# into its caller, and is called from two places, so it stays a function of
# its own.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.cown
import std.cown (Cown, Sched)
import std.string (debug)
import std.terminal
import std.terminal (Term)
import std.hint (blackbox)

fn nat_less a b -> r : a~Nat, b~Nat, b <= a, r~Nat
    (a - b) * (a - b) + (a - b) * 2 + b

fn nonzero a b -> r : a~Int, b~Int, b != 0, r~Int
    a / b + a % b - (-a) + a / b * (a % b)

fn positive a b -> r : a~Int, b~Int, 1 <= b, r~Int
    a / b + a % b - (-a) + a / b * (a % b)

fn byte_at bs i -> r : bs~Bytes, i~Nat, i < len bs, r~Nat
    bs[i] * bs[i] + bs[i] * 2 + i

fn swap x y sched -> r : x~Cown Nat, y~Cown Nat, x != y, sched~Sched, r~Io Unit
    when a = x, b = y using sched
        pure (b + 1, a + 1)

fn line n term -> r : n~Int, term~Term, r~Io Unit
    terminal.print_line (debug n) term

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let System { term, sched } = sys
    do
        # Given through `blackbox`, or the calls would be computed when compiling.
        line (nat_less (blackbox 10) (blackbox 3)) term
        line (nat_less (blackbox 3) (blackbox 3)) term
        line (nonzero (blackbox 17) (blackbox (-5))) term
        line (nonzero (blackbox (-17)) (blackbox 5)) term
        line (positive (blackbox 17) (blackbox 5)) term
        line (positive (blackbox 4) (blackbox 1)) term
        line (byte_at b"abc" (blackbox 1)) term
        line (byte_at b"abc" (blackbox 2)) term
        c <- cown.new 1 sched
        d <- cown.new 2 sched
        swap c d sched
        when a = c, b = d using sched
            do
                terminal.print_line (debug a ++ " " ++ debug b) term
                pure (a, b)
        pure Success
