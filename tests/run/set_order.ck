# Sets from `std.collection.set`: built in different orders they are `==`, `debug`
# shows them in increasing order, sequence patterns and `foldl` walk them
# from the smallest element, `take` and `drop` cut them into sets, and
# `set.from` takes any sequence.
module set_order

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.array
import std.collection.list
import std.collection.set (Set)
import std.collection.set
import std.string (debug)

fn show x term -> r : x~a, term~Term, r~Io Unit
    terminal.print_line (debug x) term

# The elements, from the smallest, by `x :: rest`.
fn walk s -> r : s~Set Int, r~List Int
    match s
        x :: rest -> x :: walk rest
        []        -> []

# The first two elements, by a list pattern.
fn first_two s -> r : s~Set Int, r~Option (Int, Int)
    match s
        [x, y]      -> Some (x, y)
        x :: y :: _ -> Some (x, y)
        _           -> None

# The first `n` elements, if there are as many, by `take`.
fn front n s -> r : n~Nat, s~Set Int, r~Set Int
    if at_least n s then take n s else set.empty

# `xs`, one by one, into `s`.
fn insert_all xs s -> r : xs~List Int, s~Set Int, r~Set Int
    match xs
        x :: rest -> insert_all rest (set.insert x s)
        []        -> s

# The numbers from `n` down to 1, from the arguments so they aren't known
# when compiling.
fn down n -> r : n~Nat, r~List Int
    if n == 0 then [] else n :: down (n - 1)

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        let k = 10 + len args
        let up = list.reverse (down k)
        let a = insert_all up set.empty
        let b = insert_all (down k) set.empty
        let c = set.from (list.reverse (down k) ++ down k)
        show (a == b) t
        show (a == c) t
        show (set.remove 3 a == set.remove 3 b) t
        show (set.insert 3 (set.remove 3 a) == a) t
        show (a == set.remove k b) t
        show a t
        show (set.from ["pear", "fig", "apple", "fig"]) t
        show (set.empty == set.from (take 0 up)) t
        show (insert_all [] set.empty) t
        show (walk a) t
        show (first_two a) t
        show (first_two (set.singleton 7)) t
        show (list.foldl (\acc x -> acc + x) 0 a) t
        show (list.foldl (\acc x -> x :: acc) [] (set.from [3, 1, 2])) t
        show (Seq.len a) t
        show (front 4 a) t
        show (if at_least 7 a then drop 7 a else a) t
        show (Seq.len (front 4 a), front 4 a == set.from [4, 3, 2, 1]) t
        show (set.from "hello", set.from (array.from [3, 1, 3])) t
        show (Some (set.from [2, 1]), [set.singleton (Some True)]) t
        pure Success
