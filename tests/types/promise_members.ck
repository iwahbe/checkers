module promise_members

# A refined function parameter's promise holds at the values of its
# parameter's type, not at every value of its representation: two
# functions that keep it agree there, which proves nothing about `==`.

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

lemma pointwise h k : h~(a -> b), k~(x~a -> (r~b, r == h x))
    ensures forall x : x~a, at k x == at h x

lemma pointwise_list h k : h~(List a -> b), k~(x~List a -> (r~b, r == h x))
    ensures forall x : x~List a, at k x == at h x

lemma pointwise_nats h k : h~(List Nat -> Int), k~(x~List Nat -> (r~Int, r == h x))
    ensures forall x : x~List Nat, at k x == at h x
