module q3b
import std.collection.array

fn put xs i x -> r : xs~Array Int, i~Nat, i < len xs, x~Int, r~Array Int, len r == len xs, r[i] == x,
                     forall j : j~Nat, j < len xs, j != i, r[j] == xs[j]
    array.set xs i x

class Put c
    fn put_in y xs -> r : y~c, xs~Array Int, r~Array Int, len r == len xs, forall j : j~Nat, 0 < j, j < len xs, r[j] == xs[j]

enum Id
    Id

# meets its class's promise by `put`'s own
instance Put Id
    fn put_in y xs -> r : r~Array Int, len r == len xs, forall k : k~Nat, k < len xs, k != 0, r[k] == xs[k]
        if 0 < len xs then put xs 0 5 else xs

fn second y xs -> r : Put c, y~c, xs~Array Int, 1 < len xs, r~Int, r == xs[1]
    (put_in y xs)[1]

fn direct xs -> r : xs~Array Int, 1 < len xs, r~Int, r == xs[1]
    (put_in Id xs)[1]

# a closed lemma runs, whatever the callee promises
lemma ran
    ensures put (array.from [1, 2, 3]) 1 9 == array.from [1, 9, 3]
