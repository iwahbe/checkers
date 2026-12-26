module names_twice_types

# A field or a type's parameter given twice. Nothing is reported of the uses:
# neither what a repeated name is nor how many there were to be is known.

record Rec
    f~Int
    g~Int
    f~String

fn two n -> r : n~Int, r~Rec
    Rec n n

fn three n -> r : n~Int, r~Rec
    Rec n n n

fn read r -> n : r~Rec, n~Bool
    r.f

fn taken_apart r -> n : r~Rec, n~Int
    match r
        Rec a b -> a + b

enum Con
    K x x : x~Int, x~String, x > 0

fn built -> r : r~Con
    K 1

enum Param a a
    P x : x~a

fn one x -> r : x~Param Int, r~Int
    match x
        P y -> y

record Header a a : a~Type, a~Int
    left~a

type Pair a a = p~(a, a)

fn first p -> r : p~Pair Int, r~Int
    0
