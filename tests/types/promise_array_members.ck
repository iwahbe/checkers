module promise_array_members

# A refined function parameter's promise over an array holds at the
# arrays whose elements are of the element type, not at every sequence
# of the element's representation: two functions that keep it agree
# there, which proves nothing about `==`.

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
