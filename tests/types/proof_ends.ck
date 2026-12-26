module proof_ends

let NOTHING = ()

fn nothing n -> r : n~Nat, r~Unit
    ()

lemma same n : n~Nat
    ensures n == n

class Counted a
    fn size_of x -> r : x~a, r~Nat
    lemma grows x : x~a
        ensures size_of x == size_of x + 1

instance Counted Int
    fn size_of x
        0
    lemma grows x
        proof
            ()

lemma by_unit n : n~Nat
    ensures n == n + 1
    proof
        ()

lemma by_let n : n~Nat
    ensures n == n + 1
    proof
        let u = ()
        u

lemma by_let_pattern n : n~Nat
    ensures n == n + 1
    proof
        let (u, _) = ((), ())
        u

lemma by_admitted_value n : n~Nat
    ensures n == n + 1
    proof
        let u = admit
        u

lemma by_constant n : n~Nat
    ensures n == n + 1
    proof
        NOTHING

lemma by_call n : n~Nat
    ensures n == n + 1
    proof
        nothing n

lemma by_type n : n~Nat
    ensures n == n + 1
    proof
        the Unit ()

lemma by_number n : n~Nat
    ensures n == n + 1
    proof
        5

lemma by_lambda n : n~Nat
    ensures n == n + 1
    proof
        \_ -> auto

lemma by_do n : n~Nat
    ensures n == n + 1
    proof
        do
            Some n

lemma by_statement n : n~Nat
    ensures n == n + 1
    proof
        ()
        ()

lemma by_if n : n~Nat
    ensures n == n + 1
    proof
        if n == 0 then () else ()

lemma by_match n : n~Nat
    ensures n == n + 1
    proof
        match (n, n)
            (0, _) | (_, 0) -> ()
            _               ->
                let u = ()
                u

lemma by_forall n : n~Nat
    ensures forall k : k~Nat, k > n
    proof
        ()

lemma by_builtin_name n : n~Nat
    ensures n == n + 1
    proof
        let __builtin = ()
        __builtin

# True, but a value isn't a proof of it either.
lemma of_true n : n~Nat
    ensures n == n
    proof
        ()

lemma by_lemma n : n~Nat
    ensures n == n
    proof
        same n

lemma by_bool n : n~Nat
    ensures n == n
    proof
        n + 0 == n

lemma steps n : n~Nat
    ensures n == n
    proof
        match n
            0 -> (auto)
            1 -> have same n
            2 -> admit
            _ ->
                ()
                have n + 0 == n
