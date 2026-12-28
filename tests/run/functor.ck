# Classes over type constructors (M25, #615): `Functor` at `List`,
# `Option` and `Array`, a program's own instance, and a function generic
# over any `Functor`, its dictionary passed at run time.
module functor

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.array
import std.string (debug)

# A pair of values of one type.
record Two a
    first~a
    second~a

instance Functor Two
    fn fmap g p
        Two (g p.first) (g p.second)

# Generic: works for any `Functor`.
fn doubled xs -> ys : Functor f, xs~f Int, ys~f Int
    fmap (\x -> x * 2) xs

# Generic, and proved for every `Functor` from its lemmas.
lemma doubled_twice xs : Functor f, xs~f Int
    ensures doubled (doubled xs) == fmap (\x -> x * 4) xs
    proof
        have Functor.fmap_comp (\x -> x * 2) (\x -> x * 2) xs

lemma doubled_list
    ensures doubled [1, 2] == [2, 4]
lemma doubled_own_instance
    ensures doubled (Two 3 4) == Two 6 8

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        terminal.print_line (debug (doubled [1, 2, 3])) t
        terminal.print_line (debug (doubled (Some 5))) t
        terminal.print_line (debug (doubled (array.from [7, 8]))) t
        let p = doubled (Two 10 20)
        terminal.print_line (debug [p.first, p.second]) t
        terminal.print_line (debug (fmap (\s -> s ++ "!") ["a", "b"])) t
        pure Success
