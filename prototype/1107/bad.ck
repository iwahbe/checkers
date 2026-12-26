module bad

import std.collection.array

# Not met by the body.
fn unmet xs -> r : xs~Array Int, r~Array Int, forall j : j~Nat, j < len xs, j < len r, r[j] == xs[j] + 1
    xs

# In its own proof, without getting smaller.
fn itself n -> r : n~Nat, r~Nat, forall j : j~Nat, r == j
    itself n

# Through each other.
fn ping n -> r : n~Nat, r~Nat, forall j : j~Nat, r > j
    pong n
fn pong n -> r : n~Nat, r~Nat, forall j : j~Nat, r > j
    ping n

# By `partial`.
partial fn forever n -> r : n~Nat, r~Nat, forall j : j~Nat, r > j
    forever n

# Over a type without values: true, and says nothing.
enum Never
fn vacuous n -> r : n~Nat, r~Nat, forall j : j~Never, j == j implies r > 100
    n
lemma uses_vacuous
    ensures forall n : n~Nat, vacuous n > 100

# Over a refined type: only its values.
type Big = n~Int, n > 10
fn refined n -> r : n~Nat, r~Bool, forall j : j~Big, r == (j > 10)
    True
fn small n k -> r : n~Nat, k~Int, r~Bool, forall j : j~Big, r == (j > 10)
    k > 5

# Under a precondition that isn't met.
fn only_pos n -> r : n~Int, n > 0, r~Int, forall j : j~Nat, j > n, r < j
    n
lemma outside
    ensures forall j : j~Nat, j > -5, only_pos (-5) < j

# In a place that isn't positive.
fn negative n -> r : n~Nat, r~Bool, (forall j : j~Nat, r == (j > 3)) implies n == 1
    True

lemma absurd xs : xs~Array Int, len xs > 0, unmet xs == xs
    ensures False
