# What would prove `False`, were it accepted.
module forall_post_absurd

import std.collection.array

fn unmet xs -> r : xs~Array Int, r~Array Int, len r == len xs, forall j : j~Nat, j < len xs, r[j] == xs[j] + 1
    xs

# By itself.
fn itself n -> r : n~Nat, r~(Nat -> Nat), forall j : j~Nat, r j > r j
    itself n

partial fn forever n -> r : n~Nat, r~(Nat -> Nat), forall j : j~Nat, r j > r j
    forever n

# Through a lemma of it.
fn by_lemma n -> r : n~Nat, r~(Nat -> Nat), forall j : j~Nat, r j > j
    have of_it n
    \x -> x

lemma of_it n : n~Nat
    ensures forall j : j~Nat, by_lemma n j > j

# Through a class's function.
class Rising c
    fn rise y -> r : y~c, r~Array Int, len r == 1, forall j : j~Nat, j < 1, r[j] > r[j]

enum One
    One

instance Rising One
    fn rise y -> r : len r == 1, forall j : j~Nat, j < 1, r[j] > r[j]
        rise y

# Of no value: true, and says nothing.
fn vacuous n -> r : n~Nat, r~(Nat -> Nat), forall j : j~Nat, j < 0, r j > r j
    \x -> 0

lemma uses_vacuous n : n~Nat, vacuous n == vacuous n
    ensures n > 100

# Only of a type's values.
type Big = n~Int, n > 10

fn of_big n -> r : n~Nat, r~(Int -> Bool), forall j : j~Big, r j
    \x -> x > 10

lemma outside
    ensures forall n : n~Nat, of_big n 5

# Only where its precondition holds.
fn positive n -> r : n~Int, n > 0, r~(Nat -> Int), forall j : j~Nat, r j == j / n
    \x -> x / n

lemma unreached n : n~Int, (if n > 0 then positive n 0 else 1) == 1
    ensures False

# Of every value of a type parameter.
fn only x -> r : Eq a, x~a, r~(a -> Bool), forall y : y~a, r y
    \y -> y == x
