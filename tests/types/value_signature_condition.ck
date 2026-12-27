module value_signature_condition

# In a condition, what a function called on a lambda's parameter uses, and a
# function passed on.
fn apply f n -> r : f~(Int -> Int), n~Int, r~Int
    f n

fn on_parameter n -> r : n~Int, r~Int
    in_lambda n

fn in_lambda n -> r : n~Int, r~Int, apply (\x -> by_lambda x) n == n
    n

fn by_lambda n -> r : n~Int, r~Int, r == n, on_parameter n == on_parameter n
    n

fn passed n -> r : n~Int, r~Int
    passing n

fn passing n -> r : n~Int, r~Int, apply by_value n == n
    n

fn by_value n -> r : n~Int, r~Int, r == n, passed n == passed n
    n
