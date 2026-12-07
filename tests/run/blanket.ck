module blanket

# A blanket instance running: `Applicative`'s `map2` at `Option` and at a
# type parameter, through `Monad`'s.

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal (Term)
import std.string (debug)

class Monad m
    fn wrap x -> r : x~a, r~m a
    fn chain mx k -> r : mx~m a, k~(a -> m b), r~m b

class Applicative f
    fn map2 g fa fb -> r : g~(a -> b -> c), fa~f a, fb~f b, r~f c

instance Applicative m : Monad m
    fn map2 g ma mb
        chain ma (\a -> chain mb (\b -> wrap (g a b)))

instance Monad Option
    fn wrap x
        Some x
    fn chain mx k
        match mx
            None   -> None
            Some x -> k x

fn add x y -> r : Monad m, x~m Int, y~m Int, r~m Int
    Applicative.map2 (\a b -> a + b) x y

export fn main args sys -> code
    do
        let System { term } = sys
        terminal.print_line (debug (Applicative.map2 (\a b -> a * b) (Some 6) (Some 7))) term
        terminal.print_line (debug (add (Some 1) None)) term
        terminal.print_line (debug (add (Some 1) (Some 2))) term
        pure Success
