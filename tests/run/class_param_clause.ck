module class_param_clause

# A clause on a class's parameter at run time: generic code with only
# `Chain m` uses `Point m`'s function, held in `Chain m`'s dictionary,
# at two types.

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal
import std.terminal (Term)
import std.string (debug)

class Point f
    fn point x -> r : x~a, r~f a

class Chain m : Point m
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b

instance Point Option
    fn point x
        Some x

instance Chain Option
    fn chain mx k
        match mx
            None   -> None
            Some x -> k x

instance Point List
    fn point x
        [x]

instance Chain List
    fn chain xs k
        match xs
            []        -> []
            x :: rest -> k x ++ chain rest k

fn pairs mx my -> r : Chain m, mx~m a, my~m b, r~m (a, b)
    chain mx (\x -> chain my (\y -> point (x, y)))

fn half n -> r : n~Int, r~Option Int
    if n % 2 == 0 then Some (n / 2) else None

export fn main args sys -> code
    do
        let System { term } = sys
        terminal.print_line (debug (pairs (half 2) (Some "a"))) term
        terminal.print_line (debug (pairs (half 3) (Some True))) term
        terminal.print_line (debug (pairs [1, 2] ["a", "b"])) term
        pure Success
