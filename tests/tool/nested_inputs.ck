# Inputs of a type inside itself: as its own argument, or at arguments it
# comes back to. Each holds finitely many types, so each is made.
module nested_inputs

enum Swap a b
    End
    Next x rest : x~a, rest~Swap b a

# Holds no value of `a`, so `Unheld a` holds no `Unheld (List a)`.
record Tag a
    n~Int

enum Unheld a
    Bare
    Tagged t : t~Tag (Unheld (List a))

# An argument computed from its own, the same one at 1.
enum Parity n : n~Nat
    ParityEnd
    Halved rest : rest~Parity (n % 2)

test triple p -> ok : p~(Int, Int, Int), ok~Bool, ok
    p == p

test lists xs -> ok : xs~List (List Int), ok~Bool, ok
    xs == xs

test options o -> ok : o~Option (Option Int), ok~Bool, ok
    o == o

test arrays xs -> ok : xs~Array (List (Array Int)), ok~Bool, ok
    xs == xs

test swapped s -> ok : s~Swap Int Bool, ok~Bool, ok
    s == s

test unheld u -> ok : u~Unheld Int, ok~Bool, ok
    True

test parity p -> ok : p~Parity 1, ok~Bool, ok
    True

# Fails for two lists with elements: shrunk to the simplest two.
test shrinks xs -> ok : xs~List (List Int), ok~Bool, ok
    match xs
        (_ :: _) :: (_ :: _) :: _ -> False
        _                         -> True
