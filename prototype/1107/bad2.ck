module bad2
import std.collection.array
import std.collection.list

# --- one over a type parameter, of which nothing is known
fn any x -> r : x~a, r~Bool, forall y : y~a, r == (y == x)
    True

fn any_false -> r : r~Bool, r == False
    any 1

# --- a class's own promise used to prove it
class Good c
    fn good y -> r : y~c, r~Nat, forall j : j~Nat, r > j

enum One
    One

instance Good One
    fn good y -> r : r~Nat, forall j : j~Nat, r > j
        good y

# --- through a class with no instance: its caller can use it, nothing can call that
fn through y -> r : Good c, y~c, r~Int, r == 1
    let n = good y
    2

# --- recursion through a lemma and a signature
fn a1 n -> r : n~Nat, r~Nat, forall j : j~Nat, r > j
    have a2 n
    n

lemma a2 n : n~Nat
    ensures forall j : j~Nat, a1 n > j
    proof
        auto

# --- a forall over functions
fn fixed f -> r : f~(Int -> Int), r~Int, forall g : g~(Int -> Int), g 0 == r
    f 0

# --- a refined result under a forall
fn neg n -> r : n~Int, r~List Nat, forall y : y~Nat, contains r y == (y == 0)
    []

# --- the partial's promise doesn't reach a total caller
partial fn never n -> r : n~Nat, r~Nat, forall j : j~Nat, r > j
    never n

fn from_partial n -> r : n~Nat, r~Nat, r > 3
    never n

# --- a promise about the arguments only
fn quiet n -> r : n~Int, r~Int, forall j : j~Nat, n > j
    n
lemma quiet_false n : n~Int, quiet n == n
    ensures n > 5
