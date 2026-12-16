# The prelude's `Monad` at `Option` and `List`, a program's own instance,
# and a function generic over any `Monad`, its dictionary passed at run
# time.
module monad

import std.system (System, ExitCode)
import std.io (Io)
import std.terminal
import std.string (debug)

# A value, or why there is none.
enum Outcome e a : e~Type, a~Type
    Fine x : x~a
    Bad x  : x~e

instance Functor (Outcome e)
    fn fmap g mx
        match mx
            Fine x -> Fine (g x)
            Bad e  -> Bad e

instance Applicative (Outcome e)
    fn pure x
        Fine x
    fn map2 g ma mb
        match ma
            Bad e  -> Bad e
            Fine x ->
                match mb
                    Bad e  -> Bad e
                    Fine y -> Fine (g x y)

instance Monad (Outcome e)
    fn bind mx k
        match mx
            Fine x -> k x
            Bad e  -> Bad e

# A value in a box; `bind` calls its continuation exactly once.
record Box a
    value~a

instance Functor Box
    fn fmap g mx
        Box (g mx.value)

instance Applicative Box
    fn pure x
        Box x
    fn map2 g ma mb
        Box (g ma.value mb.value)

instance Monad Box
    fn bind mx k -> r : mx~Box a, k~own (a -> Box b), r~Box b
        k mx.value

# `f` at each element, in order, in any monad.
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

fn boxed n -> r : n~Int, r~Box Int
    Box (n * 10)

fn around n -> r : n~Int, r~List Int
    [n - 1, n + 1]

lemma bind_some_half
    ensures bind (Some 8) half == Some 4
lemma bind_around
    ensures bind [1, 2] around == [0, 2, 1, 3]
lemma map_m_half_some
    ensures map_m half [2, 4] == Some [1, 2]
lemma map_m_even_bad
    ensures map_m even [2, 3] == Bad "odd"
lemma map_m_boxed_box
    ensures map_m boxed [1, 2] == Box [10, 20]

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (debug (map_m half [2, 4, 6])) t
        terminal.print_line (debug (map_m half [2, 3, 6])) t
        terminal.print_line (debug (map_m around [10, 20])) t
        terminal.print_line (debug (map_m even [2, 4])) t
        terminal.print_line (debug (map_m even [2, 3])) t
        terminal.print_line (debug (map_m boxed [1, 2, 3])) t
        pure Success
