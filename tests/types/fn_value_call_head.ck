module fn_value_call_head

# A call's head that is not a name but gives a function with a precondition
# (an `if`, a lambda applied to more arguments than it takes, a field): the
# call owes that precondition, as a call by name does.
fn inv x -> r : x~Int, x > 0, r~Int
    100 / x

fn plain x -> r : x~Int, r~Int
    x

fn by_if c -> r : c~Bool, r~Int
    (if c then inv else inv) 0

fn by_if_one c -> r : c~Bool, r~Int
    (if c then inv else plain) 0

fn by_if_fine c -> r : c~Bool, r~Int
    (if c then inv else plain) 1

fn by_lambda -> r : r~Int
    (\y -> inv) 1 0

fn by_lambda_fine -> r : r~Int
    (\y -> inv) 0 1

record Box
    f~(x~Int -> Int, x > 0)

fn by_field b -> r : b~Box, r~Int
    b.f 0

fn by_field_fine b -> r : b~Box, r~Int
    b.f 1
