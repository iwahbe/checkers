module proof_type

# A proof is a value whose type says what it proves: a proof may end in any
# proof of its goal, or of something that implies it with the facts in scope.

export record Box a
    x~a

lemma zero n : n~Nat
    ensures n + 0 == n

lemma pos n : n~Nat, n > 0
    ensures n >= 1

lemma ex n : n~Nat
    ensures forall k : k~Nat, k + n >= n

lemma with_let n : n~Nat
    let m = n + 1
    ensures m > n

fn ident x -> r : x~a, r~a
    x

fn feed x f -> r : x~a, f~(a -> b), r~b
    f x

lemma by_lemma n : n~Nat
    ensures n + 0 == n
    proof
        zero n

lemma by_implied n : n~Nat, n > 5
    ensures n > 0
    proof
        pos n

lemma by_forall n : n~Nat
    ensures forall k : k~Nat, k + n >= n
    proof
        ex n

lemma by_statement_let n : n~Nat
    ensures n + 1 > n
    proof
        with_let n

lemma by_branches n : n~Nat
    ensures n >= 0
    proof
        if n > 0 then pos n else zero n

lemma by_let n : n~Nat
    ensures n + 0 == n
    proof
        let p = zero n
        p

lemma by_auto n : n~Nat
    ensures n + 0 == n
    proof
        let p = auto
        p

lemma by_lemma_value n : n~Nat
    ensures n + 0 == n
    proof
        let f = zero
        f n

lemma by_generic n : n~Nat
    ensures n + 0 == n
    proof
        ident (zero n)

lemma by_function n : n~Nat
    ensures n + 0 == n
    proof
        feed n (\m -> zero m)

lemma by_list n : n~Nat
    ensures n + 0 == n
    proof
        match [zero n]
            p :: _ -> p

lemma by_tuple n : n~Nat
    ensures n + 0 == n
    proof
        let (p, _) = (zero n, 3)
        p

lemma by_record n : n~Nat
    ensures n + 0 == n
    proof
        let b = Box (zero n)
        b.x

lemma by_have n : n~Nat
    ensures n + 0 == n
    proof
        let p = zero n
        have p

lemma by_have_call n : n~Nat
    ensures n + 0 == n
    proof
        let f = zero
        have f n

# A value for the `forall` of what it proves.
lemma by_have_forall n : n~Nat
    ensures 3 + n >= n
    proof
        let p = ex n
        have p 3

lemma by_have_call_forall n : n~Nat
    ensures 3 + n >= n
    proof
        let f = ex
        have f n 3
