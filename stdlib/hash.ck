# hash.ck — hashing values to numbers.
# Values are mixed with arithmetic modulo the prime 2^61 − 1: a polynomial
# over a value's parts, then a mixing step that spreads nearby inputs
# (`1`, `2`, `3`) over the whole range. A value's hash is the same in every
# run of one build.
module std.hash

import std.core (Bool, Int, Nat, Option, Result, U64)
import std.seq (Seq)
import std.collection.list (List)
import std.collection.array (Array, Bytes)
import std.string (String)

# A number computed from a value, the same every time for equal values.
export class Hash a
    fn hash x -> h : x~a, h~U64

# The prime 2^61 − 1: every hash is below it.
let PRIME = 2305843009213693951

# A number below `PRIME`: every product of two of them fits in 128 bits,
# which native code computes without allocating.
type Part = n~Nat, n < PRIME

# `h` mixed: an affine step, a square and a multiplication, each modulo
# `PRIME`, so that inputs close together give hashes far apart.
fn mix h -> r : h~Part, r~Part
    let a = (h * 1609587929392839161 + 1442695040888963407) % PRIME
    let b = (a * a + 7046029254386353131) % PRIME
    (b * 2147483647 + a) % PRIME

# One more part `x` after the parts `h` stands for.
fn step h x -> r : h~Part, x~Part, r~Part
    (h * 1099511628211 + x + 1) % PRIME

# Numbers by value, so also `Nat`, `Char` and the fixed-width numbers.
instance Hash Int
    fn hash n
        mix (n % PRIME)

# `False` and `True` hash differently.
instance Hash Bool
    fn hash b
        if b then mix 1 else mix 0

# Strings by their bytes.
instance Hash String
    fn hash s
        mix (parts s.bytes 0)

# Arrays by their elements, in order.
instance Hash (Array a) : Hash a
    fn hash xs
        mix (elements xs 0)

# Lists by their elements, in order.
instance Hash (List a) : Hash a
    fn hash xs
        mix (elements xs 0)

# `None`, and `Some x` by `x`.
instance Hash (Option a) : Hash a
    fn hash p
        match p
            None   -> mix 0
            Some x -> mix (step 1 (Hash.hash x % PRIME))

# `Ok x` and `Err e` by their values, apart from each other.
instance Hash (Result e a) : Hash e, Hash a
    fn hash r
        match r
            Ok x  -> mix (step 1 (Hash.hash x % PRIME))
            Err e -> mix (step 2 (Hash.hash e % PRIME))

# Tuples by their parts: `(a, b, c)` is `(a, (b, c))`.
instance Hash (a, b) : Hash a, Hash b
    fn hash p
        let (x, y) = p
        mix (step (Hash.hash x % PRIME) (Hash.hash y % PRIME))

# The bytes `xs` as parts, after the parts `h` stands for.
fn parts xs h -> r : xs~Bytes, h~Part, r~Part
    match xs
        []        -> h
        x :: rest -> parts rest (step h x)

# The hashes of `xs`'s elements as parts, after the parts `h` stands for.
fn elements xs h -> r : Seq s, Hash (Seq.Elem s), xs~s, h~Part, r~Part
    match xs
        []        -> h
        x :: rest -> elements rest (step h (Hash.hash x % PRIME))
