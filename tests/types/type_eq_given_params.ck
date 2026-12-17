module type_eq_given_params

# A function's own equation between two of its type parameters holds in
# its body: either one stands for the other.

fn cast x -> r : a == b, x~a, r~b
    x

fn back x -> r : a == b, x~b, r~a
    x

lemma cast_keeps_value
    ensures cast 1 == 1
