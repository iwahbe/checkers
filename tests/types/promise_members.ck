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

lemma pointwise h k : h~(a -> b), k~(x~a -> (r~b, r == h x))
    ensures forall x : x~a, at k x == at h x

lemma pointwise_list h k : h~(List a -> b), k~(x~List a -> (r~b, r == h x))
    ensures forall x : x~List a, at k x == at h x
