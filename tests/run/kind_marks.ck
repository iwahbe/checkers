# A type constructor's `+` lets generic code drop a refinement, whatever the
# type stores: an array of small numbers is packed.
module kind_marks

import std.collection.array
import std.collection.array (Array)
import std.io (Io)
import std.string (debug)
import std.system (System, ExitCode, Success)
import std.terminal

type Small = n~Int, n >= 0, n < 200

fn widen xs -> ys : Functor f, xs~f Small, ys~f Int
    xs

fn shift xs -> ys : Functor f, xs~f Small, ys~f Int
    fmap (\x -> x + 100000) (widen xs)

enum Free f a : f~(+Type -> Type), a~Type
    Done x    : x~a
    More rest : rest~f (Free f a)

partial fn bind t g -> r : Functor f, t~Free f a, g~(a -> Free f b), r~Free f b
    match t
        Done x    -> g x
        More rest -> More (fmap (\s -> bind s g) rest)

fn wide t -> r : t~Free Array Small, r~Free Array Int
    t

export partial fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    let small = array.from [the Small 1, 2, 199]
    let tree = More (array.from [Done (the Small 7), More (array.from [Done 8])])
    do
        terminal.print_line (debug (widen small)) sys.term
        terminal.print_line (debug (shift small)) sys.term
        terminal.print_line (debug (shift [the Small 5])) sys.term
        terminal.print_line (debug (bind (wide tree) (\n -> More (array.from [Done (n + 1000)])))) sys.term
        pure Success
