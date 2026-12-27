module value_signature_constructor

# A constructor used as a value may be given anything, and a type is used by
# its name alone.
fn make f n -> r : f~(Int -> Same), n~Int, r~Same
    f n

record Same
    v~Int, by_constructor v == by_constructor v

fn by_constructor n -> r : n~Int, r~Int
    (make Same n).v

type Whole = v~Int, by_type v == by_type v

fn by_type n -> r : n~Int, r~Int
    let x = the Whole n
    x
