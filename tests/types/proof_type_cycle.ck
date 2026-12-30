module proof_type_cycle

# A proof that relies on itself proves nothing, however it reaches itself.

lemma itself n : n~Nat
    ensures n == n + 1
    proof
        itself n

lemma itself_value n : n~Nat
    ensures n == n + 1
    proof
        let f = itself_value
        f n

lemma itself_listed n : n~Nat
    ensures n == n + 1
    proof
        match [itself_listed]
            f :: _ -> f n
            []     -> auto

lemma ping n : n~Nat
    ensures n == n + 1
    proof
        pong n

lemma pong n : n~Nat
    ensures n == n + 1
    proof
        let p = ping n
        p

# Through a function whose signature needs the lemma, and which it is about.
lemma about_let n : n~Nat
    ensures by_let n != by_let n

fn by_let n -> r : n~Nat, r~Nat, r != r
    let p = about_let n
    0

lemma about_list n : n~Nat
    ensures by_list n != by_list n

fn by_list n -> r : n~Nat, r~Nat, r != r
    match [about_list]
        f :: _ ->
            have f n
            0
        []     -> 0

# What a lemma concludes is a fact about the function, wherever its proof is.
lemma mentions n : n~Nat
    ensures by_mention n == by_mention n

fn by_mention n -> r : n~Nat, r~Nat, r != r
    have mentions n
    0

# It may be, of a smaller argument.
lemma mentions_less n : n~Nat
    ensures by_less n == by_less n

fn by_less n -> r : n~Nat, r~Nat, r == 0
    match n
        0 -> 0
        _ ->
            have mentions_less (n - 1)
            0

# Through a class's lemma, which each instance proves.
export class Counted a
    fn count x -> r : x~a, r~Nat
    lemma grows x : x~a
        ensures count x == count x + 1

instance Counted Int
    fn count x
        0
    lemma grows x
        proof
            Counted.grows x

export class Same a
    fn same x -> r : x~a, r~Nat
    lemma reflexive x : x~a
        ensures same x == same x

instance Same Int
    fn same x -> r : r != r
        have Same.reflexive x
        0

instance Counted Bool
    fn count x
        0
    lemma grows x
        proof
            let p = Counted.grows 3
            p
