module computed_type_known

# A type computed from a value known at compile time is the type it
# computes, to the prover too: a call's known arguments are put into its
# parameter and result types, wherever the computed type is in them.

import std.collection.array

fn pick b -> t : b~Bool, t~Type
    if b then U8 else Int

fn at_most xs i -> r : xs~Bytes, i~Nat, i <= len xs, r~Nat
    i

# An array's elements.
fn thrice b x -> r : b~Bool, x~pick b, r~Array (pick b)
    array.repeat 3 x

fn by_elements n -> r : n~U8, r~Nat
    at_most (thrice True n) 0

# A type's argument.
fn wrap b x -> r : b~Bool, x~pick b, r~Option (pick b)
    Some x

fn by_argument n -> r : n~U8, r~Bool, r
    match wrap True n
        Some m -> m < 256
        None   -> True

# A tuple's part.
fn tag b x -> r : b~Bool, x~pick b, r~(pick b, Nat)
    (x, 0)

fn by_part n -> r : n~U8, r~Bool, r
    let (m, _) = tag True n
    m < 256

# A record's field.
record Held
    xs~Array (pick True)

fn by_field h -> r : h~Held, r~Nat
    at_most h.xs 0

# A body computing from the value: the instance's body, at it.
fn sized b x -> r : b~Bool, x~pick b, r~Array (pick b)
    if b then array.repeat 2 x else array.repeat 1 x

fn by_body n -> r : n~U8, r~Nat
    at_most (sized True n) 2
