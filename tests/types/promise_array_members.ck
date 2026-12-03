module promise_array_members

# A refined function parameter's promise over an array holds at the
# arrays whose elements are of the element type, not at every sequence
# of the element's representation. Two functions are equal when they
# agree there, so the promise proves `==`, and nothing about a sequence
# outside the type.

fn at k x -> r : k~(a -> b), x~a, r~b
    k x

lemma from_promise_bytes h k : h~(Array U8 -> Int), k~(x~Array U8 -> (r~Int, r == h x))
    ensures at k == at h

lemma from_promise_array h k : h~(Array a -> b), k~(x~Array a -> (r~b, r == h x))
    ensures at k == at h

lemma from_promise_string h k : h~(String -> Int), k~(x~String -> (r~Int, r == h x))
    ensures at k == at h

lemma pointwise_bytes h k : h~(Array U8 -> Int), k~(x~Array U8 -> (r~Int, r == h x))
    ensures forall x : x~Array U8, at k x == at h x

lemma pointwise_array h k : h~(Array a -> b), k~(x~Array a -> (r~b, r == h x))
    ensures forall x : x~Array a, at k x == at h x

# The arrays a program builds of members are members: a unit, `++`, the
# rest of a sequence pattern.
lemma at_unit h k : h~(Array U8 -> Int), k~(x~Array U8 -> (r~Int, r == h x))
    ensures at k b"a" == at h b"a"

lemma at_concat h k xs ys : h~(Array a -> b), k~(x~Array a -> (r~b, r == h x)), xs~Array a, ys~Array a
    ensures at k (xs ++ ys) == at h (xs ++ ys)

fn on_rest f xs -> r : f~(Array a -> b), xs~Array a, r~Option b
    match xs
        _ :: rest -> Some (f rest)
        []        -> None

lemma at_rest h k xs : h~(Array a -> b), k~(x~Array a -> (r~b, r == h x)), xs~Array a
    ensures on_rest k xs == on_rest h xs

# A member array's elements are members of the element type.
fn on_first f xs -> r : f~(a -> b), xs~Array a, r~Option b
    if len xs > 0 then Some (f xs[0]) else None

lemma at_element h k xs : h~(a -> b), k~(x~a -> (r~b, r == h x)), xs~Array a
    ensures on_first k xs == on_first h xs

# Used at `Array U8`, with functions that differ at a sequence holding
# `300`, they prove nothing false.
fn first b -> r : b~Array U8, r~Int
    0

fn first_clamp b -> r : b~Array U8, r~Int, r == first b
    if len b > 0 and b[0] > 255 then 1 else 0

lemma false_at_bytes u : u~Unit
    ensures False
    proof
        have from_promise_bytes first first_clamp
