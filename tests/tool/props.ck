# Tests that `checkers test` runs (§15.7, §17): ones that pass, fail,
# write output, run past their timeout, or never get inputs.
module props

import std.terminal (Term)
import std.terminal
import std.files (Fs)
import std.files
import std.io (Io)
import std.string (debug)
import std.string
import std.collection.map (Map)
import std.collection.map

fn rev xs -> r : xs~List Int, r~List Int
    match xs
        []        -> []
        x :: rest -> rev rest ++ [x]

fn sum xs -> n : xs~List Nat, n~Nat
    match xs
        []        -> 0
        x :: rest -> x + sum rest

partial fn forever n -> r : n~Int, r~Int
    forever (n + 1)

test reverse_twice xs -> ok : xs~List Int, ok~Bool, ok
    rev (rev xs) == xs

test sum_below xs -> ok : xs~List Nat, ok~Bool, ok
    sum xs < 5

test nested_result xs -> r : xs~List Int, r~List Nat
    rev xs

test map_typed -> r : r~Map Int Int, map.lookup 7 r == Some 3
    map.from [(7, 3)]

test map_inferred -> r : map.lookup 7 r == Some 4
    map.from [(7, 3)]

test once -> ok : ok~Bool, ok
    rev [1, 2] == [2, 1]

test prints t -> r : t~Term, r~Io (ok~Bool, ok)
    do
        terminal.print_line "hello from a test" t
        pure True

test keeps fs t n -> r : fs~Fs, t~Term, n~Nat, r~Io (ok~Bool, ok)
    do
        _ <- files.write b"kept" (string.bytes (debug n)) fs
        back <- files.read b"kept" fs
        terminal.print_line "wrote and read" t
        match back
            Ok b  -> pure (len b < 2)
            Err _ -> pure False

test hangs x -> ok : x~Int, ok~Bool, ok
    forever x == x

test never x -> ok : x~Int, x * x == 1000000, ok~Bool, ok
    True
