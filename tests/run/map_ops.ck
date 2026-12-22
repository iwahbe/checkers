# Each function of `std.collection.map`, on maps built from the arguments' count, so
# they run when the program does: `debug` shows a map by increasing key,
# `from` keeps the last value given for a key, and `==` doesn't depend on
# the order keys were put in.
module map_ops

import std.system (System, ExitCode, Success)
import std.io (Io)
import std.terminal (Term)
import std.terminal
import std.collection.list
import std.collection.map (Map)
import std.collection.map
import std.string (debug)

fn show x term -> r : x~a, term~Term, r~Io Unit
    terminal.print_line (debug x) term

# `k` keys from `from`, `step` apart, each with its square.
fn squares from step k -> r : from~Int, step~Int, k~Nat, r~List (Int, Int)
    if k == 0 then [] else (from, from * from) :: squares (from + step) step (k - 1)

# One more than the value there, or 0 where there is none.
fn bump o -> r : o~Option Int, r~Option Int
    match o
        Some d -> Some (d + 1)
        None   -> Some 0

fn drop_it o -> r : o~Option Int, r~Option Int
    None

fn add key a b -> r : key~Int, a~Int, b~Int, r~Int
    a + b

fn both key a b -> r : key~Int, a~Int, b~String, r~(Int, String)
    (a, b)

fn big key d -> r : key~Int, d~Int, r~Bool
    d > 10

fn plus key d -> r : key~Int, d~Int, r~Int
    key + d

fn negate d -> r : d~Int, r~Int
    0 - d

# The keys, from the smallest, by `(key, _) :: rest`.
fn walk m -> r : m~Map Int Int, r~List Int
    match m
        (key, _) :: rest -> key :: walk rest
        []               -> []

fn sum total d -> r : total~Int, d~Int, r~Int
    total + d

# The first two pairs of `m` and those after the fourth, as maps.
fn ends m -> r : m~Map Int Int, r~(Map Int Int, Map Int Int)
    if at_least 4 m then (take 2 m, drop 4 m) else (m, m)

# The first two values of `m`.
fn first_values m -> r : m~Map Int Int, r~List Int
    let vs = map.values m
    if at_least 2 vs then list.from (take 2 vs) else []

export fn main args sys -> code : args~List Bytes, sys~System, code~Io ExitCode
    do
        let t = sys.term
        let z = the Int (len args)
        let evens = map.from (squares z 2 6)
        let threes = map.map_with_key plus (map.from (list.reverse (squares z 3 4)))
        let names = map.from [(z, "zero"), (z + 3, "three"), (z + 4, "four")]
        show (the (Map Int Int) map.empty) t
        show (map.singleton z "a") t
        show evens t
        show threes t
        show (map.lookup 4 evens, map.lookup 5 evens, map.has 4 evens, map.has 5 evens) t
        show (map.insert 5 25 evens) t
        show (map.insert 4 0 evens) t
        show (map.remove 4 evens) t
        show (map.remove 5 evens) t
        show (map.alter 4 bump evens, map.alter 5 bump evens) t
        show (map.alter 4 drop_it evens, map.alter 5 drop_it evens) t
        show (map.min evens, map.max evens, map.min (the (Map Int Int) map.empty)) t
        show (map.from [(z + 1, "a"), (z + 2, "b"), (z + 1, "c")]) t
        show (map.from [(z + 1, "a"), (z + 1, "b"), (z + 2, "c"), (z + 2, "d")]) t
        show (map.keys evens) t
        show (map.values evens, list.from (map.values evens)) t
        show (map.filter big evens) t
        show (map.map_with_key plus evens) t
        show (fmap negate evens) t
        show (map.union evens threes) t
        show (map.union_with add evens threes) t
        show (map.intersection_with both evens names) t
        show (map.difference evens threes) t
        show (map.difference evens names) t
        show (map.split 4 evens) t
        show (map.split 5 evens) t
        show (map.range 2 8 evens, map.range 4 4 evens) t
        show (map.insert 1 "x" (map.insert 2 "y" map.empty) == map.insert 2 "y" (map.insert 1 "x" map.empty)) t
        show (map.union evens threes == map.union evens (map.remove 0 threes), map.singleton 1 "a" == map.singleton 1 "b") t
        show (Seq.len evens, Seq.len (map.union evens threes), at_least 6 evens, at_least 7 evens) t
        show (walk evens, list.foldl sum 0 (map.values evens), Seq.len (map.values evens)) t
        show (ends evens, first_values evens) t
        pure Success
