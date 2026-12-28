module names_twice_patterns

import std.cown (Cown, Sched)
import std.files (File)
import std.io (Io)

# A variable bound twice by one pattern, or by what binds several together.
# Nothing is reported of the uses.

record Rec
    a~Int
    b~String

fn arm p -> r : p~(Int, String), r~Int
    match p
        (x, x) if x > 0 -> x
        (y, _) -> y

fn inside r -> n : r~Rec, n~Int
    match r
        Rec { a, b = a } -> a

fn by_let p -> r : p~(Int, String), r~Int
    let (x, x) = p
    x + 1

fn by_line p -> r : p~Option (Int, String), r~Option Int
    do
        (x, x) <- p
        Some (x + 1)

fn by_lambda n -> r : n~Int, r~Int
    (\x x -> x + 1) "a" n

fn by_when a b s -> u : a~Cown Int, b~Cown String, s~Sched, u~Io ()
    when x = a, x = b using s
        pure (x, x)

fn by_forall n -> r : n~Int, h: (forall x x : x~Int, x~String, x == n), r~Int
    n

fn by_type f -> r : f~(x~Int -> x~Int, x > 1), r~Int
    f 1

# How a resource is used, and what recursion is on, isn't known either.
fn resource p -> r : p~(File, File), r~Int
    let (x, x) = p
    0

fn recursion p -> r : p~(List Int, Int), r~Int
    match p
        (_ :: x, x) -> recursion (x, x)
        _           -> 0

# One field given two patterns.
fn field r -> n : r~Rec, n~Int
    match r
        Rec { a = x, a = y } -> x + y

fn field_alone r -> n : r~Rec, n~Int
    match r
        Rec { a, a } -> a

# One alternative of two.
fn alternative p -> r : p~(Int, Int), r~Int
    match p
        (x, 1) | (x, x) -> x
        _               -> 0
