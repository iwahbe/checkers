# Inputs of a type that holds itself at arguments made from its own: each
# value is finite, though its type may hold infinitely many types. Most tests
# fail for a value with a few levels, shrunk to the simplest.
module growing_inputs

enum Nest a
    End
    More x next : x~a, next~Nest (List a)

enum Count n : n~Nat
    Stop
    Next x next : x~Nat, next~Count (n + 1), x >= n

enum Parity n : n~Nat
    ParityEnd
    Halved rest : rest~Parity (n % 2)

enum Ping a
    PingEnd x : x~a
    PingTo p  : p~Pong (List a)

record Pong a
    ping~Option (Ping a)

# Its arguments change places, and one grows.
enum Turn a b
    TurnEnd x : x~a
    Turned t  : t~Turn b (List a)

# Twice as many values of `a` at each level.
enum Perfect a
    Leaf x  : x~a
    Twice p : p~Perfect (a, a)

# A type constructor made from the one given.
record Compose f g a : f~(Type -> Type), g~(Type -> Type)
    c~f (g a)

enum Up f : f~(Type -> Type)
    UpEnd x : x~f Int
    UpTo u  : u~Up (Compose List f)

# Only a type made for itself is a function, and no value of it is held.
record Tag a
    n~Int

enum Unheld a
    Bare
    Tagged tag next : tag~Tag a, next~Unheld (a -> a)

fn below c -> r : c~Count n, r~Nat
    match c
        Stop        -> 0
        Next _ rest -> 1 + below rest

fn depth u -> r : u~Up f, r~Nat
    match u
        UpEnd _ -> 0
        UpTo v  -> 1 + depth v

fn all_first p n -> ok : p~(a -> Bool), n~Nest a, ok~Bool
    match n
        More x _ -> p x
        End      -> True

test nested n -> ok : n~Nest Int, ok~Bool, ok
    match n
        More _ (More _ (More _ _)) -> False
        _                          -> True

test refined n -> ok : n~Nest Nat, ok~Bool, ok
    all_first (\x -> x >= 0) n

test counted c -> ok : c~Count 0, ok~Bool, ok
    below c < 3

test parity p -> ok : p~Parity 5, ok~Bool, ok
    match p
        Halved (Halved _) -> False
        _                 -> True

test mutual p -> ok : p~Ping Int, ok~Bool, ok
    match p
        PingTo (Pong (Some (PingTo _))) -> False
        _                               -> True

test turning t -> ok : t~Turn Int Bool, ok~Bool, ok
    match t
        Turned (Turned (Turned _)) -> False
        _                          -> True

test perfect p -> ok : p~Perfect Int, ok~Bool, ok
    match p
        Twice (Twice _) -> False
        _               -> True

test constructor u -> ok : u~Up List, ok~Bool, ok
    depth u >= 0

test unheld u -> ok : u~Unheld Int, ok~Bool, ok
    match u
        Tagged _ (Tagged _ _) -> False
        _                     -> True
