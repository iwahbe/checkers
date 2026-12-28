# A test's result with a refinement given to a field through a type that is
# computed: a parameter applied, a function's, a class's. Each test but those
# of `met` and `declared` fails at the smallest input that breaks it.
module checked_results

import std.collection.array
import std.io (Io)
import std.seq (Seq)

type Small = n~Int, n < 3

type Short a = xs~List a, len xs < 2

fn below m n -> r : m~Nat, n~Int, r~Bool
    n < m

type Below m = n~Int, below m n

record Of f a : f~(Type -> Type), a~Type
    x~f a

record Compose f g a : f~(Type -> Type), g~(Type -> Type), a~Type
    x~f (g a)

enum Choice f a : f~(Type -> Type), a~Type
    Empty
    One x : x~f a

fn listed a -> r : a~Type, r~Type
    List a

record Listed a
    x~listed a

record Chosen a
    b~Bool
    x~(if b then a else String)

# `n` values, as a tuple.
fn vector n a -> r : n~Nat, a~Type, r~Type
    if n == 0 then () else (a, vector (n - 1) a)

record Vector a
    n~Nat
    xs~vector n a

# Holds itself at a larger argument.
enum Nest f a : f~(Type -> Type), a~Type
    End x     : x~f a
    More next : next~Nest f (List a)

# Holds itself at a larger type constructor.
enum Deep f a : f~(Type -> Type), a~Type
    Here x     : x~f a
    There next : next~Deep (Compose f List) a

record First s : Seq s
    e~Seq.Elem s

test applied n -> r : n~Int, r~Of List Small
    Of [n]

test applied_in_list n -> r : n~Int, r~List (Of List Small)
    [Of [0], Of [n]]

test applied_in_action n -> r : n~Int, r~Io (Of List Small)
    pure (Of [n])

test applied_array n -> r : n~Int, r~Of Array Small
    Of (array.from [n])

test applied_twice n -> r : n~Int, r~Compose List Listed Small
    Compose [Listed [n]]

test applied_function n -> r : n~Int, r~Of (\a -> List (List a)) Small
    Of [[n]]

test applied_refined n -> r : n~Int, r~Of List (Short Int)
    Of [[1], [n, n]]

test applied_refined_in_refined n -> r : n~Int, r~Of List (Short Small)
    Of [[n]]

test applied_to_input m n -> r : m~Nat, n~Nat, r~Of List (Below m)
    Of [n]

test in_constructor n -> r : n~Int, r~Choice List Small
    One [n]

test by_function n -> r : n~Int, r~Listed Small
    Listed [n]

test by_field n -> r : n~Int, r~Chosen Small
    Chosen True n

test by_recursion n -> r : n~Int, r~Vector Small
    Vector 2 (0, n, ())

test nested n -> r : n~Int, r~Nest List Small
    More (More (End [[[n]]]))

test deep n -> r : n~Int, r~Deep List Small
    There (Here (Compose [[n]]))

test class_type n -> r : n~Int, r~First (List Small)
    First n

test met n -> r : n~Int, r~(Of List Small, Chosen Small, First (List Small))
    (Of [n % 3], Chosen False "a", First (n % 3))

# What a field is declared with is proved, not run.
record Declared a
    x~Small
    y~a

test declared n -> r : n~Int, r~Declared Small
    Declared 0 (n % 3)
