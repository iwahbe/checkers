module class_alias_specification

# A class used at a refinement alias is checked in a type or a specification
# as in a body: else `wrong` and `use_wrong` would prove `False`.

class Make t
    fn make n -> r : n~Int, r~t

instance Make Int
    fn make n
        n

fn natural x -> r : x~Nat, r~Bool, r
    x >= 0

lemma wrong n : n~Int
    ensures natural (the Nat (make n))

lemma use_wrong x : x~Int
    ensures False
    proof
        have wrong (-1)

lemma right n : n~Int, n >= 0
    ensures natural (make n)

lemma by_let n : n~Int
    let m = the Nat (make n)
    ensures m == n

fn precondition n -> r : n~Int, natural (make n), r~Int
    n

fn postcondition n -> r : n~Int, r~Int, natural (make n)
    n

type Refined = n~Int, natural (make n)

record Invariant
    n~Int, natural (make n)

record Sized k : k~Nat
    v~Int

fn in_type n s -> r : n~Int, s~Sized (make n), r~Int
    n

test tested n -> ok : n~Int, natural (make n), ok~Bool, ok
    True

# Through generic code, and as a value.
fn made n -> r : Make t, n~Int, r~t
    make n

lemma generic n : n~Int
    ensures natural (made n)

fn applied f n -> r : f~(Int -> Nat), n~Int, r~Bool, r
    f n >= 0

lemma value n : n~Int
    ensures applied make n
