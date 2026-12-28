module spec_invariant

# A specification builds only values of their types: a constructor's
# invariant and a refined type argument are obligations there, as in a body.

record Pos
    n~Int, n > 0

type Small = n~Int, n < 10

fn count xs -> r : xs~List Small, r~Nat
    match xs
        []        -> 0
        _ :: rest -> 1 + count rest

lemma built n : n~Int
    ensures (Pos n).n == n

lemma listed x : x~Int
    ensures count [x] == 1

fn pre_built n -> r : n~Int, (Pos n).n == n, r~Int
    n

fn pre_listed x -> r : x~Int, count [x] == 1, r~Int
    x

fn post_built n -> r : n~Int, r~Int, (Pos r).n == r
    n

fn post_listed x -> r : x~Int, r~Int, count [r] == 1
    x

# Each is proved where a condition before it says so.
lemma built_after n : n~Int, n > 0
    ensures (Pos n).n == n

lemma listed_after x : x~Int, x < 10
    ensures count [x] == 1

fn pre_built_after n -> r : n~Int, n > 0, (Pos n).n == n, r~Int
    n

fn post_listed_after x -> r : x~Int, x < 10, r~Int, r == x, count [r] == 1
    x
