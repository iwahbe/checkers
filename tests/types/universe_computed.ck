module universe_computed

# A type computed by a function refused, which would never end: the
# function's error alone.

# Hurkens' form of Girard's paradox: were `P` a type it can hold, `boom`
# would be a value of a type without values, by no recursion.
record P a : a~Type
    holds~(a -> Type)

type U = u~(t~Type -> ((P (P t) -> t) -> P (P t)))

fn tau t -> u : t~P (P U), u~U
    \x -> \f -> P (\p -> t.holds (P (\w -> p.holds (f (w x f)))))

fn sigma s -> r : s~U, r~P (P U)
    s U tau

fn sig x p -> t : x~U, p~P U, t~Type
    (sigma x).holds p

fn delta -> r : r~P U
    P (\y -> ((p~P U -> (sig y p -> p.holds (tau (sigma y)))) -> Int))

fn omega -> r : r~U
    tau (P (\p -> (x~U -> (sig x p -> p.holds x))))

fn lem1 p h1 -> r : p~P U, h1~(x~U -> (sig x p -> p.holds x)), r~p.holds omega
    h1 omega (\x -> h1 (tau (sigma x)))

fn dd -> t : t~Type
    (p~P U -> (sig omega p -> p.holds (tau (sigma omega))))

fn lem2 -> r : r~(dd -> Int)
    lem1 delta (\x -> \h2 -> \h3 -> h3 delta h2 (\p -> h3 (P (\y -> p.holds (tau (sigma y))))))

fn lem3 -> r : r~dd
    \p -> lem1 (P (\y -> p.holds (tau (sigma y))))

fn boom -> r : r~Int
    lem2 lem3

fn pick n -> t : n~Int, t~Type
    if n == 0 then Int else Bool

fn uses x -> r : x~pick boom, r~Bool
    True
