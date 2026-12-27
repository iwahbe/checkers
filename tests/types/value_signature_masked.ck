module value_signature_masked

# A use of a function whose measure can't be compared is reported whatever
# else is called at the same place.
fn apply f n -> r : f~(Nat -> Int), n~Nat, r~Int
    f n

fn as_value n -> r : n~Nat, r~Int, other 0 == other 0
    decreasing n
    1 + apply as_value n

fn in_lambda n -> r : n~Nat, r~Int
    decreasing n
    given n

fn given n -> r : n~Nat, r~Int, apply (\x -> in_lambda x) n == apply (\x -> in_lambda x) n, other 0 == other 0
    0

fn other n -> r : n~Nat, r~Int
    decreasing n
    if n == 0 then 0 else other (n - 1)
