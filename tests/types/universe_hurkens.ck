module universe_hurkens

# Hurkens' form of Girard's paradox: were `P` a type it can hold, `boom`
# would be a value of a type without values, by no recursion.

enum Empty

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
    P (\y -> ((p~P U -> (sig y p -> p.holds (tau (sigma y)))) -> Empty))

fn omega -> r : r~U
    tau (P (\p -> (x~U -> (sig x p -> p.holds x))))

fn lem1 p h1 -> r : p~P U, h1~(x~U -> (sig x p -> p.holds x)), r~p.holds omega
    h1 omega (\x -> h1 (tau (sigma x)))

fn dd -> t : t~Type
    (p~P U -> (sig omega p -> p.holds (tau (sigma omega))))

fn lem2 -> r : r~(dd -> Empty)
    lem1 delta (\x -> \h2 -> \h3 -> h3 delta h2 (\p -> h3 (P (\y -> p.holds (tau (sigma y))))))

fn lem3 -> r : r~dd
    \p -> lem1 (P (\y -> p.holds (tau (sigma y))))

fn boom -> r : r~Empty
    lem2 lem3
