# A class over a type constructor with `pure` and `bind`, as `Functor` is
# declared (M25): instances for `Option`, for a type of two parameters with
# its first fixed, and for a function from a state; one function generic
# over any of them.
module monad

import std.system (System, ExitCode)
import std.terminal (Term)
import std.terminal
import std.string (debug)

class Monad m
    fn pure x -> r : x~a, r~m a
    fn bind mx k -> r : mx~m a, k~(a -> m b), r~m b

instance Monad Option
    fn pure x
        Some x
    fn bind mx k
        match mx
            None   -> None
            Some x -> k x

# `Result` with its parameters the other way round: the error first, so
# that `Outcome e` is short of the value's type.
enum Outcome e a : e~Type, a~Type
    Fine x : x~a
    Bad x  : x~e

instance Monad (Outcome e)
    fn pure x
        Fine x
    fn bind mx k
        match mx
            Fine x -> k x
            Bad e  -> Bad e

# A value computed from a state, with the state after it.
record State s a
    step~(s -> (a, s))

instance Monad (State s)
    fn pure x
        State (\s -> (x, s))
    fn bind mx k
        State $ \s ->
            let (x, s) = mx.step s
            (k x).step s

# Generic: `f` at each element, in order, in any monad.
fn map_m f xs -> r : Monad m, f~(a -> m b), xs~List a, r~m (List b)
    match xs
        []        -> pure []
        x :: rest ->
            bind (f x) $ \y ->
                bind (map_m f rest) $ \ys ->
                    pure (y :: ys)

fn half n -> r : n~Int, r~Option Int
    if n % 2 == 0 then Some (n / 2) else None

fn even n -> r : n~Int, r~Outcome String Int
    if n % 2 == 0 then Fine n else Bad "odd"

# `n` with the count before it; the count goes up by one.
fn numbered n -> r : n~Int, r~State Int (Int, Int)
    State (\count -> ((count, n), count + 1))

check bind (Some 8) half == Some 4
check bind (bind (Some 6) half) half == None
check map_m half [2, 4] == Some [1, 2]
check map_m even [2, 3] == Bad "odd"
check (map_m numbered [7, 8]).step 0 == ([(0, 7), (1, 8)], 2)

export fn main args sys -> code : args~List String, sys~System, code~ExitCode
    let t = sys.term
    terminal.print_line (debug (map_m half [2, 4, 6])) t
    terminal.print_line (debug (map_m half [2, 3, 6])) t
    terminal.print_line (debug (map_m even [2, 4])) t
    terminal.print_line (debug (map_m even [2, 3])) t
    terminal.print_line (debug ((map_m numbered [7, 8, 9]).step 10)) t
    Success
