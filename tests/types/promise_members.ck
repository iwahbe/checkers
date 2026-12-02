module promise_members

# A refined function parameter's promise holds at the values of its
# parameter's type. Two functions are equal when they agree there, so the
# promise proves `==`, and nothing about a value outside the type.

fn at k x -> r : k~(a -> b), x~a, r~b
    k x

lemma from_promise h k : h~(a -> b), k~(x~a -> (r~b, r == h x))
    ensures at k == at h

lemma from_promise_list h k : h~(List a -> b), k~(x~List a -> (r~b, r == h x))
    ensures at k == at h

lemma from_promise_nats h k : h~(List Nat -> Int), k~(x~List Nat -> (r~Int, r == h x))
    ensures at k == at h

record Span
    lo~Int
    hi~Int, lo <= hi

lemma from_promise_spans h k : h~(Span -> Int), k~(x~Span -> (r~Int, r == h x))
    ensures at k == at h

fn sign_of k x -> r : k~(y~a -> s~Int, s > 0), x~a, r~Int
    if k x > 0 then 1 else 2

fn one x -> r : x~a, r~Int
    1

lemma from_promise_const k : k~(y~a -> s~Int, s > 0)
    ensures sign_of k == one

fn two x -> r : x~a, r~Int
    2

# `a` may have no values, and then any two functions of it are equal.
lemma differs_const k : k~(y~a -> s~Int, s > 0)
    ensures sign_of k != two

lemma pointwise h k : h~(a -> b), k~(x~a -> (r~b, r == h x))
    ensures forall x : x~a, at k x == at h x

lemma pointwise_list h k : h~(List a -> b), k~(x~List a -> (r~b, r == h x))
    ensures forall x : x~List a, at k x == at h x

lemma pointwise_nats h k : h~(List Nat -> Int), k~(x~List Nat -> (r~Int, r == h x))
    ensures forall x : x~List Nat, at k x == at h x

# Used at types with fewer values than their representation, they prove
# nothing false.

fn by_nat x -> r : x~Nat, r~Int
    x

fn by_clamp x -> r : x~Nat, r~Int, r == by_nat x
    if x > 0 then x else 0

lemma false_at_nat u : u~Unit
    ensures False
    proof
        have from_promise by_nat by_clamp

fn first xs -> r : xs~List Nat, r~Int
    0

fn first_clamp xs -> r : xs~List Nat, r~Int, r == first xs
    match xs
        Nil      -> 0
        Cons h _ -> if h >= 0 then 0 else 1

lemma false_at_nats u : u~Unit
    ensures False
    proof
        have from_promise_nats first first_clamp

fn width s -> r : s~Span, r~Int
    0

fn width_clamp s -> r : s~Span, r~Int, r == width s
    if s.lo <= s.hi then 0 else 1

lemma false_at_spans u : u~Unit
    ensures False
    proof
        have from_promise_spans width width_clamp

fn plus_one x -> r : x~Nat, r~Int, r > 0
    x + 1

lemma false_at_const u : u~Unit
    ensures False
    proof
        have from_promise_const plus_one
